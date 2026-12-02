// Exact 10- and 11-run words. The <=9-run part is supplied separately.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <vector>
#include <gmpxx.h>
#include <omp.h>

using U = unsigned __int128;
using W = uint64_t;
static constexpr int MAX_M = 127;

struct WordSums {
    int b, m, shift, head_bits, key_shift;
    U mask, limit;
    W approx_mask, window;
    U full[MAX_M][MAX_M + 1]{};
    W top[MAX_M][MAX_M + 1]{};
    WordSums(int b, int m): b(b), m(m), shift(std::max(m-64,0)),
        head_bits(std::min({22,m-b,m-shift})), key_shift(m-shift-head_bits),
        mask((U(1)<<m)-1), limit(U(1)<<b),
        approx_mask(m-shift==64?~W(0):(W(1)<<(m-shift))-1), window(W(1)<<(b-shift)) {
        // Newton inverse. Unsigned overflow implements reduction modulo 2^128.
        U inverse=1;
        for(int i=0;i<7;++i)inverse*=2-3*inverse;
        if((3*inverse&mask)!=1)std::abort();
        U power=1;
        for(int k=1;k<m;++k) {
            power=(2*power*inverse)&mask;
            for(int s=0;s<m;++s) {
                full[k][s]=(power<<s)&mask;
                top[k][s]=W(full[k][s]>>shift);
            }
        }
    }
};

struct Entry { U left; W approx; int s2, next; };
struct Result { W hits=0, unresolved=0; unsigned max_steps=0; std::vector<U> values; };
static unsigned descent(U n) {
    mpz_class z=(W)(n>>64);
    z<<=64; z+=(W)n;
    unsigned steps=0;
    while(mpz_sizeinbase(z.get_mpz_t(),2)>71 && steps<100000) {
        if(mpz_odd_p(z.get_mpz_t())) { z*=3; z+=1; }
        z>>=1;
        ++steps;
    }
    return steps;
}

struct Index {
    const WordSums& w;
    std::vector<int> head, used;
    std::vector<W> bloom;
    std::vector<Entry> records;
    const unsigned bloom_mask;
    Index(const WordSums& w):w(w),head(1u<<w.head_bits,-1),
        bloom(1u<<std::max(0,w.head_bits-6),0),bloom_mask((1u<<w.head_bits)-1) {}
    unsigned key(W x) const { return unsigned((x&w.approx_mask)>>w.key_shift); }
    void reset() {
        for(int h:used)head[h]=-1;
        std::fill(bloom.begin(),bloom.end(),0);
        records.clear(); used.clear();
    }
    void insert(int key,U left,W approx,int s2) {
        if(head[key]<0)used.push_back(key);
        records.push_back({left,approx,s2,head[key]});
        head[key]=int(records.size()-1);
        bloom[unsigned(key)>>6]|=W(1)<<(key&63);
    }
    void build(int k3) {
        int max_s2=w.m-k3-5;
        for(int s2=2;s2<=max_s2;++s2)for(int s1=1;s1<s2;++s1)
            for(int k2=2;k2<k3;++k2) {
                U fixed=w.full[k2][s1]-w.full[k2][s2]+w.full[k3][s2];
                W approx=w.top[k2][s1]-w.top[k2][s2]+w.top[k3][s2];
                for(int k1=1;k1<k2;++k1) {
                    U left=(fixed+w.full[k1][0]-w.full[k1][s1])&w.mask;
                    W t=approx+w.top[k1][0]-w.top[k1][s1];
                    // True full sum differs from 2^shift times its signed
                    // truncated sum by <5*2^shift in either direction.
                    unsigned first=key(-t-6),last=key(-t+w.window+6);
                    unsigned h=first;
                    for(;;) {
                        insert(h,left,t,s2);
                        if(h==last)break;
                        h=(h+1)&bloom_mask;
                    }
                }
            }
    }
    void probe(W right,int s3,int s4,int s5,int k3,int k4,int k5,Result& out) const {
        unsigned h=key(right);
        if(!(bloom[h>>6]&(W(1)<<(h&63))))return;
        for(int n=head[h];n>=0;n=records[n].next) {
            const Entry& e=records[n];
            if(e.s2>=s3)continue;
            W trunc=(e.approx+right+6)&w.approx_mask;
            if(trunc>w.window+12)continue;
            U x=(e.left-w.full[k3][s3]+w.full[k4][s3]-w.full[k4][s4]+w.full[k5][s4]-w.full[k5][s5]-1)&w.mask;
            if(x>=w.limit)continue;
            ++out.hits;
            out.values.push_back(x);
            unsigned steps=descent(x);
            out.max_steps=std::max(out.max_steps,steps);
            if(steps>=100000)++out.unresolved;
        }
    }
    Result scan(int k3) {
        reset(); build(k3);
        Result out;
        for(int k4=k3+1;k4<w.m-5;++k4)for(int k5=k4+1;k5<w.m-4;++k5) {
            int max_s4=w.m-k5-1;
            for(int s3=3;s3<max_s4;++s3) {
                W first=w.top[k4][s3]-w.top[k3][s3];
                for(int s4=s3+1;s4<=max_s4;++s4) {
                    W base=first-w.top[k4][s4]+w.top[k5][s4];
                    probe(base,s3,s4,w.m,k3,k4,k5,out);
                    for(int s5=s4+1;s5<=max_s4;++s5)
                        probe(base-w.top[k5][s5],s3,s4,s5,k3,k4,k5,out);
                }
            }
        }
        return out;
    }
};

int main(int argc,char**argv) {
    if(argc!=4 && argc!=5 && argc!=6)return 2;
    int b=std::atoi(argv[1]),m=std::atoi(argv[2]),threads=std::atoi(argv[3]);
    if(m<17||m>126||b<std::max(m-62,8)||m-b<4||threads<1||threads>4)return 2;
    int lo=argc==6?std::atoi(argv[4]):3,hi=argc==6?std::atoi(argv[5]):m-7;
    if(lo<3||hi>m-7||lo>hi)return 2;
    WordSums words(b,m);
    std::vector<Result> parts(m);
    #pragma omp parallel num_threads(threads)
    {
        Index index(words);
        #pragma omp for schedule(dynamic,1)
        for(int k=lo;k<=hi;++k)parts[k]=index.scan(k);
    }
    W hits=0,unresolved=0;unsigned max_steps=0;
    for(int k=lo;k<=hi;++k) {
        hits+=parts[k].hits; unresolved+=parts[k].unresolved;
        max_steps=std::max(max_steps,parts[k].max_steps);
    }
    std::vector<U> ordered;
    for(const auto& partition:parts)
        ordered.insert(ordered.end(),partition.values.begin(),partition.values.end());
    std::sort(ordered.begin(),ordered.end());
    if(std::adjacent_find(ordered.begin(),ordered.end())!=ordered.end())return 3;
    if(argc==5) {
        std::ofstream output(argv[4],std::ios::binary);
        if(!output)return 4;
        for(U x:ordered) {
            for(int j=0;j<16;++j) {
                output.put(char(uint8_t(x)));
                x>>=8;
            }
        }
        if(!output)return 4;
    }
    std::cout<<"B="<<b<<" M="<<m<<" k3="<<lo<<".."<<hi<<" words=10,11 hits="<<hits
             <<" unresolved="<<unresolved<<" max_steps="<<max_steps<<"\n";
    return unresolved!=0;
}
