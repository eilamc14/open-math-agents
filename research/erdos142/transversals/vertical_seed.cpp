// Exact finite certificate for a vertical seed in prime-length AP transversals.
//
// Let p>=29 be prime, N=p(p-1)+3, and let at most p+1 holes hit every
// p-term AP in [0,N). Each of the p-1 full rows of length p has a hole.
// At most two full rows are nonsingleton, so at least one singleton run
// has L=floor((p-1)/3)=ceil((p-3)/3) rows. We prove that any run of this
// length is constant in column. Longer runs follow from overlapping
// windows of length L.
//
// Write a_i=b_i-b_(i+1) for its m=L-1 successive column drops. They are
// nonnegative, since two adjacent singleton holes cannot have gap >p.
// They sum to at most p-1. A q-row window of singleton rows, q<=L,
// realizes all residues modulo q, since it contains q disjoint p-APs
// of step q. Comparing adjacent windows proves b_(i+q)=b_i modulo q;
// subtracting two such congruences gives a_(i+q)=a_i modulo q.
//
// For a positive drop a<p-1, the two neighboring holes are equal mod
// d=p-a. A window of p*d sites forces every residue mod d to occur in
// the entire hole set, leaving at most (p+1)-d=a+1 repeated incidences.
// The pairs counted for this drop connect consecutive holes in sorted
// order and form a forest in each residue class, so their total is at
// most a+1. The same bound is trivial for a=p-1.
//
// For p>=251 one can avoid the search. The q=2 and q=3 tests imply
// that every drop is even and no a_i equals p modulo 3. The q=3 test
// also excludes adjacent mixed residues: the two permitted residues
// are 0 and -p, and their sum equals 2p modulo 3. Hence all drops
// belong to one class modulo 6. Since m >= (p-6)/3, a positive minimum
// is at most 3 and thus must be 2. If 2 is the minimum, at most three
// drops equal 2 and the rest are at least 8, giving total >=8m-18>p-1.
// Therefore there is a zero, and all drops are multiples of 6.
//
// If A is the smallest positive drop there are at least m-(p-1)/A
// zeroes, all at distances dividing A from an index with drop A.
// Thus there are at most 2*tau(A) zeroes, where tau counts divisors.
// For A=6 the lower bound is (p-11)/6>8. For A=12 it is
// (3p-23)/12>12. For A>=18 it is at least (5p-35)/18, which is
// greater than 4p/15 for p>=251. Meanwhile 2*tau(A)<=4*sqrt(A)
// <=4*sqrt(p)<=4p/15. This excludes positive drops.
//
// This program exhausts the remaining primes between 29 and 250.
// Run: c++ -O3 -std=c++17 vertical_seed.cpp -o vertical_seed && ./vertical_seed

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

bool is_prime(int n) {
    if (n < 2) return false;
    for (int q = 2; q*q <= n; ++q) {
        if (n % q == 0) return false;
    }
    return true;
}

class SingletonRun {
public:
    explicit SingletonRun(int prime)
        : p(prime), L((p-1)/3), m(L-1), drops(m,-1), counts(p),
          legal(L,std::vector<char>(p,true)) {
        // If two holes are h rows apart, and the total drop is a,
        // their distance p*h-a must be indivisible by every q>h up
        // to L. Such a pair fits in a q-row window inside the run.
        for (int h=1; h<L; ++h) {
            for (int a=0; a<p; ++a) {
                for (int q=h+1; q<=L; ++q) {
                    if ((p*h-a)%q==0) {
                        legal[h][a]=false;
                        break;
                    }
                }
            }
        }
    }

    bool has_nonvertical_run() {
        // Every valid assignment has an index attaining its minimum.
        // Try all such anchors and possible minimum values.
        for (anchor=0; anchor<m; ++anchor) {
            order.clear();
            for (int i=0; i<m; ++i) {
                if (i!=anchor) order.push_back(i);
            }
            std::sort(order.begin(),order.end(),[&](int a,int b) {
                return std::abs(a-anchor)>std::abs(b-anchor);
            });
            for (minimum=0; minimum*m<p; ++minimum) {
                if (!legal[1][minimum]) continue;
                assign(anchor,minimum);
                if (search(0,p-1-minimum,minimum>0)) return true;
                unassign(anchor,minimum);
            }
        }
        return false;
    }

    std::uint64_t visited() const { return nodes; }

private:
    int p,L,m;
    std::vector<int> drops,counts,order;
    std::vector<std::vector<char>> legal;
    int anchor=0,minimum=0;
    std::uint64_t nodes=0;

    void assign(int i,int a) {
        drops[i]=a;
        ++counts[a];
    }

    void unassign(int i,int a) {
        drops[i]=-1;
        --counts[a];
    }

    bool pair_constraints(int i,int a) const {
        if (a>0 && counts[a]>=a+1) return false;
        for (int j=0; j<m; ++j) {
            if (drops[j]>=0 && (drops[j]-a)%(j-i)!=0) return false;
        }
        return true;
    }

    bool window_constraints(int i) const {
        // Only fully assigned contiguous windows through i are new.
        int left_sum=0;
        for (int left=i; left>=0 && drops[left]>=0; --left) {
            left_sum+=drops[left];
            if (left_sum>=p || !legal[i-left+1][left_sum]) return false;
            int sum=left_sum;
            for (int right=i+1; right<m && drops[right]>=0; ++right) {
                sum+=drops[right];
                if (sum>=p || !legal[right-left+1][sum]) return false;
            }
        }
        return true;
    }

    bool search(int at,int budget,bool positive_seen) {
        ++nodes;
        if (at==m-1) return positive_seen;
        const int i=order[at];
        const int distance=std::abs(i-anchor);
        const int upper=budget-minimum*(m-2-at);
        // Distance divides the difference from the minimum anchor.
        for (int a=minimum; a<=upper; a+=distance) {
            if (!pair_constraints(i,a)) continue;
            assign(i,a);
            if (window_constraints(i) && search(at+1,budget-a,positive_seen||a>0))
                return true;
            unassign(i,a);
        }
        return false;
    }
};

int main() {
    std::uint64_t nodes=0;
    int primes=0;
    for (int p=29; p<=250; ++p) {
        if (!is_prime(p)) continue;
        SingletonRun run(p);
        if (run.has_nonvertical_run()) {
            std::cerr<<"Nonvertical candidate at p="<<p<<"\n";
            return 1;
        }
        nodes+=run.visited();
        ++primes;
    }
    std::cout<<"Vertical seed certified for "<<primes<<" primes; "<<nodes<<" states.\n";
}
