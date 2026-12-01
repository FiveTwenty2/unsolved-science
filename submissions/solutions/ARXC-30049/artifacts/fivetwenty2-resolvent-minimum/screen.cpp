// g++ -O3 -std=c++17 screen.cpp -o screen
// Reads headerless graph6 graphs of orders 2 to 9, one per line.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

using Integer = std::int64_t;
using Row = std::array<Integer, 9>;
using Matrix = std::array<Row, 9>;

// Signs of the coefficients of P(x + shift), ignoring zero coefficients.
// Coefficients in p are supplied in descending order. Horner's rule below
// constructs the translated polynomial in ascending order.
int variations(const Row& p, int n, int shift) {
    Row q{};
    for (int i = 0; i < n; ++i) {
        for (int j = i; j > 0; --j)
            q[j] = shift * q[j] + q[j - 1];
        q[0] = shift * q[0] + p[i];
    }
    int last = 0, changes = 0;
    for (int i = 0; i < n; ++i) {
        if (q[i] == 0) continue;
        int sign = q[i] > 0 ? 1 : -1;
        if (last != 0 && last != sign) ++changes;
        last = sign;
    }
    return changes;
}

int main() {
    std::string line;
    long long graphs = 0, pairs = 0, identical = 0, candidates = 0;
    while (std::getline(std::cin, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        if (line.empty()) continue;
        const int n = line.front() - 63;
        if (n < 2 || n > 9 || int(line.size()) != 1 + (n*(n-1)/2 + 5)/6)
            throw std::runtime_error("unexpected graph6 line");
        int neighbors[9][9]{}, degree[9]{}, bit = 0;
        for (int v = 1; v < n; ++v)
            for (int u = 0; u < v; ++u, ++bit)
                if (((line[1 + bit / 6] - 63) >> (5 - bit % 6)) & 1) {
                    neighbors[u][degree[u]++] = v;
                    neighbors[v][degree[v]++] = u;
                }
        int sum_degrees = 0;
        for (int i = 0; i < n; ++i) sum_degrees += degree[i];

        // Faddeev-LeVerrier: adj(xI-A) = sum M_k x^(n-1-k).
        Matrix matrix{}, cofactors{};
        for (int i = 0; i < n; ++i) matrix[i][i] = cofactors[i][0] = 1;
        for (int k = 1; k < n; ++k) {
            Matrix next{};
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < degree[i]; ++j)
                    for (int col = 0; col < n; ++col)
                        next[i][col] += matrix[neighbors[i][j]][col];
            Integer trace = 0;
            for (int i = 0; i < n; ++i) trace += next[i][i];
            if (trace % k != 0) throw std::runtime_error("nonintegral coefficient");
            for (int i = 0; i < n; ++i) {
                next[i][i] -= trace / k;
                cofactors[i][k] = next[i][i];
            }
            matrix = next;
        }
        ++graphs;
        for (int u = 0; u < n; ++u) for (int v = u + 1; v < n; ++v) {
            ++pairs;
            Row difference{};
            for (int k = 0; k < n; ++k)
                difference[k] = cofactors[u][k] - cofactors[v][k];
            if (std::all_of(difference.begin(), difference.end(), [](Integer x){return x == 0;})) {
                ++identical;
                continue;
            }
            // The spectral radius is at least the average degree. Descartes'
            // rule after this integer shift bounds all roots above the radius.
            if (variations(difference, n, sum_degrees / n) >= 2) {
                ++candidates;
                std::cout << line << ' ' << u << ' ' << v << '\n';
            }
        }
    }
    std::cerr << "graphs=" << graphs << " pairs=" << pairs
              << " identically_tied=" << identical << " unresolved=" << candidates << '\n';
}
