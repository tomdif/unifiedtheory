// Counts in a time-sorted unit round cylinder. The six coordinates are
// (unit spatial 4-vector, cos t, sin t). Only differences shorter than pi
// are used. No N by N matrix is stored.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <thread>
#include <vector>

using Index = std::int32_t;

static inline double margin(const double *a, const double *b) {
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3]
         - a[4]*b[4] - a[5]*b[5];
}

extern "C" double counts(const double *x, Index n, Index base, Index high,
                         Index *past, Index *future, Index *early,
                         Index *internal, Index *bins, Index width, Index threads) {
    std::vector<std::vector<Index>> f(threads, std::vector<Index>(n,0));
    std::vector<std::vector<Index>> e(threads, std::vector<Index>(n,0));
    std::vector<double> gaps(threads,3.0);
    std::vector<std::thread> pool;
    for (Index k=0; k<threads; ++k) {
        pool.emplace_back([&,k] {
            double gap = 3.0;
            for (Index j=0; j<n; ++j) {
                if ((j/width) % threads != k) continue;
                Index *by_time = bins + (j/width)*n;
                Index p=0, local=0;
                const double *v=x+6*j;
                for (Index i=0; i<j; ++i) {
                    const double d=margin(x+6*i,v);
                    gap=std::min(gap,std::abs(d));
                    if (d>0) {
                        ++p; ++f[k][i]; ++by_time[i];
                        if (j<high) ++e[k][i];
                        if (i>=base) ++local;
                    }
                }
                past[j]=p;
                internal[j]=local;
            }
            gaps[k]=gap;
        });
    }
    for (auto &t : pool) t.join();
    for (Index i=0; i<n; ++i) {
        future[i]=early[i]=0;
        for (Index k=0; k<threads; ++k) {
            future[i]+=f[k][i];
            early[i]+=e[k][i];
        }
    }
    return *std::min_element(gaps.begin(),gaps.end());
}
