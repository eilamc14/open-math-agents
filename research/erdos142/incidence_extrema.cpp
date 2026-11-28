// Finite certificates for the function f(k) in Ahmed, Dybizbanski and Snevily.
// Build with c++ -std=c++17 -O3 incidence_extrema.cpp -o incidence_extrema.
// Theorem APIncidence.bound_of_cover in Incidence.lean is the reduction:
// for each residue, partition the finite profile into strictly increasing
// subsequences. A constant-incidence fiber uses each color at most once on
// the left half. The program constructs and checks such a coloring.
#include <algorithm>
#include <functional>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

struct Certificate {
    int halfLength;      // k = 2s+1
    int halfBound;
    int span;            // interval [0,N], containing N+1 integers
    int degree;
    std::vector<int> leftWitness;
};

const std::vector<Certificate> certificates{
    {1, 2, 4, 2, {0, 1}},
    {2, 4, 17, 11, {4, 5, 6, 7}},
    {3, 7, 177, 132, {72, 75, 76, 77, 78, 79, 83}},
    {4, 10, 1401, 1033, {585, 588, 589, 590, 591, 592, 593, 594, 598, 599}},
    {5, 13, 10208, 7477, {4446, 4447, 4448, 4452, 4453, 4454, 4455, 4457, 4458, 4459, 4462, 4463, 4469}},
    {6, 19, 142027, 102885, {60690, 60691, 60697, 60698, 60699, 60700, 60701, 60702, 60703,
                              60704, 60705, 60706, 60707, 60708, 60709, 60716, 60717, 60718, 60719}},
    {7, 22, 1807033, 1303900, {795216, 795217, 795223, 795224, 795225, 795228, 795229, 795230,
                               795231, 795232, 795233, 795235, 795236, 795237, 795238, 795239,
                               795244, 795245, 795246, 795247, 795254, 795255}}
};

int incidence(int s, int span, int x) {
    int count = 0;
    for (int i = 0; i <= 2 * s; ++i) {
        int j = 2 * s - i;
        int left = i == 0 ? span : x / i;
        int right = j == 0 ? span : (span - x) / j;
        count += std::min(left, right);
    }
    return count;
}

void checkWitness(const Certificate& c) {
    std::vector<int> points;
    for (int x : c.leftWitness) {
        points.push_back(x);
        points.push_back(c.span - x);
    }
    std::sort(points.begin(), points.end());
    if (points.size() != static_cast<std::size_t>(2 * c.halfBound) ||
        std::adjacent_find(points.begin(), points.end()) != points.end())
        throw std::logic_error("incorrect witness size");
    for (int x : points)
        if (x < 0 || x > c.span || incidence(c.halfLength, c.span, x) != c.degree)
            throw std::logic_error("invalid incidence witness");
}

void checkColoring(const Certificate& c, int firstResidue, int stride) {
    const int s = c.halfLength;
    int period = s;
    for (int b = s + 1; b <= 2 * s; ++b)
        period = std::lcm(period, b);
    const int width = period + s * (s + 1) - 1;
    std::vector<int> middle(width), profile(width), last(c.halfBound);
    for (int x = 0; x < width; ++x)
        middle[x] = x / s;
    for (int residue = firstResidue; residue < period; residue += stride) {
        profile = middle;
        for (int b = s + 1; b <= 2 * s; ++b) {
            const int remainder = residue % b;
            // Subtract one exactly at positions with x mod b > residue mod b.
            for (int start = 0; start < width; start += b)
                for (int x = start + remainder + 1; x < std::min(start + b, width); ++x)
                    --profile[x];
        }
        // All profile values are >= -s. Last values stay in descending
        // order, so binary search chooses a color whose value can increase.
        std::fill(last.begin(), last.end(), -s - 1);
        for (int value : profile) {
            const auto color = std::upper_bound(last.begin(), last.end(), value, std::greater<int>());
            if (color == last.end() || *color >= value)
                throw std::logic_error("finite increasing-subsequence cover failed");
            *color = value;
        }
    }
    std::cout << "k=" << 2 * s + 1 << "  certified multiplicity="
              << 2 * c.halfBound << "  moduli=" << period << "  positions per residue="
              << width << "  witness interval length=" << c.span + 1 << '\n';
}

int main(int argc, char** argv) {
    int firstResidue = 0;
    int stride = 1;
    if (argc != 1) {
        if (argc != 3 || std::string(argv[1]) != "--part" ||
            std::string(argv[2]).size() != 1 || argv[2][0] < '0' || argv[2][0] > '3') {
            std::cerr << "Usage: incidence_extrema [--part 0|1|2|3]\n";
            return 2;
        }
        firstResidue = argv[2][0] - '0';
        stride = 4;
        std::cout << "Checking residue classes congruent to " << firstResidue << " modulo four.\n";
    }
    for (const auto& c : certificates) {
        checkWitness(c);
        checkColoring(c, firstResidue, stride);
    }
}
