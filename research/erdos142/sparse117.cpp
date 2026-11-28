// Exhaustively test whether a 69-point 5-AP-free subset of [117] can have
// a residue class modulo 5 with at most four elements.
// Build and run: c++ -std=c++20 -O3 sparse.cpp -o sparse && ./sparse
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Mask = uint32_t;
constexpr int width = 24;
constexpr int n = 117;
constexpr int maxWords = (10157 + 63) / 64;
using Bits = std::array<uint64_t, maxWords>;

std::vector<Mask> patternsWithHoles(int length, int holeCount) {
    std::vector<Mask> ap, result;
    for (int d = 1; 4*d < length; ++d)
        for (int a = 0; a + 4*d < length; ++a) {
            Mask mask = 0;
            for (int j = 0; j < 5; ++j) mask |= Mask(1) << (a + j*d);
            ap.push_back(mask);
        }
    const Mask full = (Mask(1) << length) - 1;
    // Enumerate the masks of fixed weight in increasing numerical order.
    for (Mask holes = (Mask(1) << holeCount) - 1; holes <= full;) {
        bool valid = true;
        for (Mask progression : ap)
            if (!(progression & holes)) { valid = false; break; }
        if (valid) result.push_back(full ^ holes);
        const Mask low = holes & -holes;
        const Mask carry = holes + low;
        holes = carry | ((holes ^ carry) >> (std::countr_zero(low) + 2));
    }
    return result;
}

struct Edge {
    int a, b, c, last, sparse;
};

bool examine(int sparse, int count, int deficient) {
    std::array<int, 5> roles{-1, -1, -1, -1, sparse};
    std::array<std::vector<Mask>, 5> options;
    for (int r = 0, j = 0; r < 5; ++r)
        if (r != sparse) roles[j++] = r;
    auto length = [](int r) { return r == 1 || r == 2 ? 24 : 23; };
    auto choices = [&](int r) -> std::size_t {
        if (r == deficient) return length(r) == 24 ? 4011 : 10157;
        return length(r) == 24 ? 40 : 619;
    };
    std::sort(roles.begin(), roles.begin() + 4,
              [&](int left, int right) { return choices(left) < choices(right); });
    for (int j = 0; j < 4; ++j) {
        options[j] = patternsWithHoles(length(roles[j]), roles[j] == deficient ? 8 : 7);
        if (options[j].size() != choices(roles[j])) std::abort();
    }
    // Index the patterns of the largest remaining class in a bitset.
    const int patterns = options[3].size();
    const int words = (patterns + 63) / 64;
    const int lastHoleCount = roles[3] == deficient ? 8 : 7;
    std::array<std::vector<int>, 5> members;
    std::array<int, n+1> index{};
    for (int i = 1; i <= n; ++i) {
        int j = 0;
        while (roles[j] != i % 5) ++j;
        index[i] = j*24 + members[j].size();
        members[j].push_back(i);
    }
    // A progression with step coprime to 5 uses each residue exactly once.
    std::vector<Edge> crossing;
    for (int d = 1; 4*d < n; ++d) {
        if (d % 5 == 0) continue;
        for (int a = 1; a + 4*d <= n; ++a) {
            int x[5];
            for (int j = 0; j < 5; ++j) {
                int k = index[a+j*d];
                x[k/24] = k%24;
            }
            crossing.push_back({x[0],x[1],x[2],x[3],x[4]});
        }
    }
    std::array<Bits, width> avoids{};
    Bits all{};
    for (int i = 0; i < patterns; ++i) {
        all[i/64] |= uint64_t(1) << (i%64);
        for (int j = 0; j < width; ++j)
            if (!(options[3][i] >> j & 1))
                avoids[j][i/64] |= uint64_t(1) << (i%64);
    }
    for (Mask a : options[0])
        for (Mask b : options[1]) {
            // If classes a and b contain their progression points, the
            // positions in c determine which positions in the last class
            // would complete a progression through the given sparse point.
            Mask blocks[width][3][256]{};
            for (const auto &edge : crossing)
                if ((a >> edge.a & 1) && (b >> edge.b & 1))
                    blocks[edge.sparse][edge.c/8][1 << (edge.c%8)] |= Mask(1) << edge.last;
            // Precompute unions over the three 8-bit chunks of class c.
            for (auto &point : blocks)
                for (auto &chunk : point)
                    for (unsigned mask = 1; mask < 256; ++mask)
                        chunk[mask] |= chunk[mask & (mask - 1)] | chunk[mask & -mask];
            for (Mask c : options[2]) {
                // survives[i] contains last-class patterns that leave at
                // least i+1 of the sparse points processed so far usable.
                std::array<Bits, 3> survives{};
                unsigned lo = c & 255, mid = c >> 8 & 255, hi = c >> 16;
                for (int p = 0; p < length(sparse); ++p) {
                    const auto &point = blocks[p];
                    Mask blocked = point[0][lo] | point[1][mid] | point[2][hi];
                    if (std::popcount(blocked) > lastHoleCount) continue;
                    Bits allowed = all;
                    while (blocked) {
                        const Bits &row = avoids[std::countr_zero(blocked)];
                        for (int k = 0; k < words; ++k) allowed[k] &= row[k];
                        blocked &= blocked - 1;
                    }
                    for (int k = 0; k < words; ++k) {
                        uint64_t hit = survives[count - 2][k] & allowed[k];
                        if (hit) {
                            int last = 64*k + std::countr_zero(hit);
                            std::array<Mask,4> dense{a,b,c,options[3][last]};
                            for (int j = 0; j < 4; ++j)
                                for (unsigned i = 0; i < members[j].size(); ++i)
                                    if (dense[j] >> i & 1) std::cout << members[j][i] << ' ';
                            Mask unavailable = 0;
                            for (const auto &edge : crossing)
                                if ((a >> edge.a & 1) && (b >> edge.b & 1) &&
                                    (c >> edge.c & 1) && (dense[3] >> edge.last & 1))
                                    unavailable |= Mask(1) << edge.sparse;
                            int selected = 0;
                            for (int i = 0; i < length(sparse) && selected < count; ++i)
                                if (!(unavailable >> i & 1)) {
                                    std::cout << members[4][i] << ' ';
                                    ++selected;
                                }
                            std::cout << '\n';
                            return true;
                        }
                        for (int i = count - 2; i > 0; --i)
                            survives[i][k] |= survives[i-1][k] & allowed[k];
                        survives[0][k] |= allowed[k];
                    }
                }
            }
        }
    std::cout << "No witness at sparse residue " << sparse << " with count " << count
              << " and deficient residue " << deficient << std::endl;
    return false;
}

int main(int argc, char **argv) {
    // Six holes admit no pattern in either length. Deleting points from a
    // larger pattern would produce a six-hole pattern, so the maxima are
    // bounded by 16 and 17 in lengths 23 and 24, respectively.
    if (!patternsWithHoles(23, 6).empty() || !patternsWithHoles(24, 6).empty())
        std::abort();

    // Reflection i -> 118-i exchanges classes 0 and 3, and 1 and 2.
    // With three sparse points all four others must reach their upper bounds.
    // With four, a short sparse class requires one unit of deficit elsewhere.
    constexpr std::array<std::array<int, 3>, 9> cases{{
        {0, 3, -1}, {4, 3, -1}, {1, 4, -1},
        {0, 4, 1}, {0, 4, 2}, {0, 4, 3}, {0, 4, 4}, {4, 4, 0}, {4, 4, 1},
    }};
    int first = 0;
    if (argc == 2 && argv[1][0] >= '0' && argv[1][0] <= '8' && argv[1][1] == '\0') {
        first = argv[1][0] - '0';
    } else if (argc != 1) {
        std::cerr << "Pass a case index from 0 through 8 to resume.\n";
        return 2;
    }
    for (std::size_t i = first; i < cases.size(); ++i) {
        auto [sparse, count, deficient] = cases[i];
        if (examine(sparse, count, deficient)) return 1;
    }
    if (first == 0)
        std::cout << "Verified that a 69-point set needs at least five points per residue.\n";
}
