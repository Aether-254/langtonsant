// Candidate credits for the six-deep fresh triangle. The verifier
// reconstructs all seven launches from each reachable mask independently.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <iostream>
#include <stdexcept>
#include <vector>

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    constexpr unsigned queued = 128;
    std::vector<uint8_t> table(1u << 28);
    std::deque<unsigned> work{0};
    table[0] = queued | 1;
    unsigned reached = 1, peak = 1;
    while (!work.empty()) {
        const auto mask = work.front();
        work.pop_front();
        table[mask] &= queued - 1;
        for (int port = 0; port <= 6; ++port) {
            int x = 0, y = port, dir = 0;
            if (port % 2) {
                x = port;
                y = 0;
                dir = 3;
            }
            auto b = mask;
            for (int step = 0; ; ++step) {
                if (step >= 64) throw std::runtime_error("insufficient fuel");
                if (x + y > 6) break;
                if (x < 0 || y < 0) {
                    const unsigned next = table[mask] + (port == 0);
                    if (next >= queued) throw std::runtime_error("credit overflow");
                    if (next > (table[b] & (queued - 1))) {
                        if (!table[b]) ++reached;
                        if (!(table[b] & queued)) work.push_back(b);
                        table[b] = queued | next;
                        peak = std::max(peak, next);
                    }
                    break;
                }
                const int i = (x + y) * (x + y + 1) / 2 + x;
                // Directions in clockwise order, starting at east.
                dir = (dir + ((b >> i) & 1 ? 3 : 1)) % 4;
                b ^= 1u << i;
                x += (dir == 0) - (dir == 2);
                y += (dir == 3) - (dir == 1);
            }
        }
    }
    std::cout << "reachable=" << reached << " peak=" << peak - 1 << '\n';
    if (peak != 53 || reached != 22716439) return 1;
    auto *out = std::fopen(argv[1], "wbx");
    if (!out) return 1;
    const auto written = std::fwrite(table.data(), 1, table.size(), out);
    return std::fclose(out) || written != table.size();
}
