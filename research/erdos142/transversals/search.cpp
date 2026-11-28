// Exhaust minimum-size hitting sets for positive-step k-APs in [0,n).
#include <algorithm>
#include <iostream>
#include <limits>
#include <vector>

class HittingSearch {
    int length;
    int size;
    int max_step;
    std::vector<std::vector<int>> deadlines;
    std::vector<int> required;

    // Number of disjoint k-APs left in this residue class after its last hole.
    int blocks(int deadline, int step) const {
        if (deadline >= size) return 0;
        return 1 + (size - 1 - deadline) / (length * step);
    }

public:
    unsigned long long nodes = 0;
    std::vector<int> holes;

    HittingSearch(int k, int n)
        : length(k), size(n), max_step((n - 1) / (k - 1)),
          deadlines(max_step + 1), required(max_step + 1) {
        for (int d = 1; d <= max_step; ++d) {
            for (int r = 0; r < d; ++r) {
                int last = r + (k - 1) * d;
                deadlines[d].push_back(last);
                required[d] += blocks(last, d);
            }
        }
    }

    bool can_hit(int start, int budget) {
        ++nodes;
        int latest = size;
        for (int d = 1; d <= max_step; ++d) {
            if (required[d] > budget) return false;
            latest = std::min(latest, *std::min_element(deadlines[d].begin(), deadlines[d].end()));
        }
        if (latest == size) return true;
        if (budget == 0) return false;

        std::vector<int> previous(max_step + 1);
        for (int next = latest; next >= start; --next) {
            bool possible = true;
            for (int d = 1; d <= max_step; ++d) {
                int old = deadlines[d][next % d];
                if (required[d] - blocks(old, d) + blocks(next + length * d, d) > budget - 1) {
                    possible = false;
                    break;
                }
            }
            if (!possible) continue;
            for (int d = 1; d <= max_step; ++d) {
                int &deadline = deadlines[d][next % d];
                previous[d] = deadline;
                required[d] += blocks(next + length * d, d) - blocks(deadline, d);
                deadline = next + length * d;
            }
            holes.push_back(next);
            if (can_hit(next + 1, budget - 1)) return true;
            holes.pop_back();
            for (int d = 1; d <= max_step; ++d) {
                int &deadline = deadlines[d][next % d];
                required[d] += blocks(previous[d], d) - blocks(deadline, d);
                deadline = previous[d];
            }
        }
        return false;
    }
};

int main() {
    int k, n, budget;
    while (std::cin >> k >> n >> budget) {
        if (k < 2 || n < 1 || budget < 0 || n > std::numeric_limits<int>::max() / 3) return 1;
        HittingSearch search(k, n);
        bool feasible = search.can_hit(0, budget);
        std::cout << k << " " << n << " " << budget << " " << feasible
                  << " " << search.nodes << "\n";
        if (feasible) {
            for (int hole : search.holes) std::cout << hole << " ";
            std::cout << "\n";
        }
    }
}
