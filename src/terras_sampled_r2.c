/* Independent two-/three-run enumeration, using sampled pattern matching. */
#include <gmp.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <limits.h>
#include <errno.h>
#include <sys/resource.h>

_Static_assert(GMP_NUMB_BITS == 64 && sizeof(mp_limb_t) == 8, "requires 64-bit GMP limbs");

static uint64_t window(const mp_limb_t *z, int pos, int width) {
    uint64_t mask = (UINT64_C(1) << width) - 1;
    if (pos < 0) return -pos >= width ? 0 : (z[0] << -pos) & mask;
    uint64_t lo = z[pos/64];
    int shift = pos%64;
    if (shift + width <= 64) return (lo >> shift) & mask;
    return ((lo >> shift) | (z[pos/64+1] << (64-shift))) & mask;
}

/* For odd Y=z(1-2^s) mod 2^N we need Y<=2^b. s=0 here denotes the
   two-run case Y=z. */
static int exact(mpz_t scratch, const mp_limb_t *z, int N, int b, int s) {
    mpz_t input;
    mpz_init(input);
    mpz_import(input, (size_t)(N+63)/64, -1, sizeof(*z), 0, 0, z);
    if (s) {
        mpz_mul_2exp(scratch, input, s);
        mpz_sub(scratch, input, scratch);
    } else mpz_set(scratch, input);
    mpz_fdiv_r_2exp(scratch, scratch, N);
    int hit = b == 0 ? mpz_cmp_ui(scratch, 1) == 0 : mpz_sizeinbase(scratch, 2) <= (size_t)b;
    mpz_clear(input);
    return hit;
}

static long long count(int B, int M, int threads) {
    int W = M-B;
    uint64_t mask = (UINT64_C(1)<<W)-1;
    int sample_bits = W/2 < 16 ? W/2 : 16;
    if (!sample_bits) sample_bits = 1;
    unsigned sample_mask = (1u<<sample_bits)-1;
    int stride = 1;
    while (stride < 32 && 2*stride-1+sample_bits <= W) stride*=2;
    int blocks = threads*16 < B ? threads*16 : B;
    long long hits = 0;
    #pragma omp parallel num_threads(threads) reduction(+:hits)
    {
        mp_limb_t *z = calloc((size_t)(M+63)/64+1, sizeof(*z));
        uint32_t *table = calloc((size_t)sample_mask+1, sizeof(*table));
        if (!z || !table) abort();
        mpz_t tmp, mod, three;
        mpz_inits(tmp, mod, three, NULL);
        mpz_set_ui(three,3);
        #pragma omp for schedule(dynamic,1)
        for (int block = 0; block < blocks; ++block) {
            int start = 1+(int)((long long)B*block/blocks);
            int stop = 1+(int)((long long)B*(block+1)/blocks);
            mpz_set_ui(mod,1); mpz_mul_2exp(mod,mod,M-start);
            mpz_powm_ui(tmp,three,(unsigned long)start,mod);
            if (!mpz_invert(tmp,tmp,mod)) abort();
            size_t written;
            size_t limbs = (size_t)(M-start+63)/64;
            for (size_t j=0;j<limbs;++j) z[j]=0;
            mpz_export(z,&written,-1,sizeof(*z),0,0,tmp);
            for (int k=start; k<stop; ++k) {
                int N=M-k, b=B-k;
                if (b==0) {
                    for (int s=0; s<N; ++s) hits+=exact(tmp,z,N,b,s);
                    break;
                }
                uint64_t target=window(z,b,W), prev=(target-1)&mask;
                hits += (target==0);
                for (int d=0; d<stride; ++d) {
                    uint32_t bit=UINT32_C(1)<<d;
                    table[(target>>d)&sample_mask]|=bit;
                    table[(prev>>d)&sample_mask]|=bit;
                }
                /* s=1..b is sampled; its start p=b-s ranges from 0 to b-1. */
                for (int q=0; q<=b-1+stride-1; q+=stride) {
                    unsigned sample=(unsigned)(z[q/64]>>(q%64))&sample_mask;
                    /* The final word can straddle a limb when stride <16. */
                    if (q%64+sample_bits>64) sample=(unsigned)window(z,q,sample_bits);
                    uint32_t candidates=table[sample];
                    while (candidates) {
                        int d=__builtin_ctz(candidates);
                        candidates &= candidates-1;
                        int p=q-d;
                        if (p<0 || p>=b) continue;
                        uint64_t w=window(z,p,W);
                        if (w==target || w==prev) hits+=exact(tmp,z,N,b,b-p);
                    }
                }
                for (int s=b+1; s<N; ++s) {
                    uint64_t w=window(z,b-s,W);
                    if (w==target || w==prev) hits+=exact(tmp,z,N,b,s);
                }
                for (int d=0; d<stride; ++d) {
                    table[(target>>d)&sample_mask]=0;
                    table[(prev>>d)&sample_mask]=0;
                }
                if (k+1<stop) {
                    /* With input carry zero GMP gives 3*output=input mod 2^(64*n). */
                    mp_size_t n=(N-1+63)/64;
                    mpn_divexact_by3(z,z,n);
                }
            }
        }
        mpz_clears(tmp,mod,three,NULL);
        free(table); free(z);
    }
    return hits;
}

static int number(const char *s) {
    char *end;
    errno=0;
    long n=strtol(s,&end,10);
    return errno || *end || end==s || n<1 || n>10000000 ? -1 : (int)n;
}
int main(int argc, char **argv) {
    if (argc!=4) return 2;
    int B=number(argv[1]), M=number(argv[2]), threads=number(argv[3]);
    if (B<1 || M<=B || M-B>58 || threads<1 || threads>4) return 2;
    printf("sampled start B=%d M=%d threads=%d\n",B,M,threads);
    fflush(stdout);
    double start=omp_get_wtime();
    long long hits=count(B,M,threads);
    struct rusage usage;
    if (getrusage(RUSAGE_SELF,&usage)) return 2;
    printf("sampled done hits=%lld elapsed_s=%.6f maxrss_kib=%ld\n",hits,omp_get_wtime()-start,usage.ru_maxrss);
    return 0;
}
