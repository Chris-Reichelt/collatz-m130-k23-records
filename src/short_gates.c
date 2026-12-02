/* Extract every positive result of the five GMP acceptance predicates in
   the pinned upstream enumeration. Queries below use one thread. */
#include <gmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static int chosen_runs;
static unsigned long long seen, high, unresolved;
static unsigned largest_steps;
static mpz_t state, triple;
static int evidence_cmp(mpz_srcptr x, mpz_srcptr limit) {
    int sign=mpz_cmp(x,limit);
    if(sign>=0)return sign;
    ++seen;
    mpz_set(state,x);
    for(int j=0;j<chosen_runs;++j){
        mpz_add_ui(state,state,1);
        mp_bitcnt_t k=mpz_scan1(state,0);
        if(!k)abort();
        mpz_fdiv_q_2exp(state,state,k);
        mpz_ui_pow_ui(triple,3,k);
        mpz_mul(state,state,triple);
        mpz_sub_ui(state,state,1);
        mpz_fdiv_q_2exp(state,state,mpz_scan1(state,0));
    }
    if(mpz_sizeinbase(state,2)<=144)return sign;
    ++high;
    unsigned steps=0;
    while(mpz_sizeinbase(state,2)>71 && steps<100000){
        if(mpz_odd_p(state)){mpz_mul_ui(state,state,3);mpz_add_ui(state,state,1);}
        mpz_fdiv_q_2exp(state,state,1);
        ++steps;
    }
    if(steps>largest_steps)largest_steps=steps;
    if(mpz_sizeinbase(state,2)>71)++unresolved;
    return sign;
}
#undef mpz_cmp
#define mpz_cmp evidence_cmp
#define main upstream_gate_main
#include <terras_super_ladder.c>
#undef main
#undef mpz_cmp

int main(int argc,char**argv){
    if(argc!=4)return 2;
    chosen_runs=atoi(argv[1]);int B=atoi(argv[2]),M=atoi(argv[3]);
    if(B<71||B>110||M<=B||M>170||chosen_runs<2||chosen_runs>5)return 2;
    mpz_inits(state,triple,NULL);
    long long hits;
    if(chosen_runs==2){
        PrecompP pc;precomp_init(&pc,B,M);
        hits=count_hits_t23_precomp(&pc,B);precomp_clear(&pc);
    }else hits=count_hits_exact(chosen_runs,B,M,1);
    mpz_clears(state,triple,NULL);
    printf("r=%d B=%d M=%d hits=%lld trajectories=%llu reached_144=%llu unresolved=%llu max_extra_steps=%u\n",
           chosen_runs,B,M,hits,seen,high,unresolved,largest_steps);
    return unresolved || hits<0 || (unsigned long long)hits!=seen;
}
