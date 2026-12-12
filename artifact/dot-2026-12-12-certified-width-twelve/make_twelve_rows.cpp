// Deterministic witness generator for the projected span-twelve roster.
// This is NOT a trusted verifier. The emitted vectors and every hint
// are validated after decoding by the Lean row checker.
//   c++ -O3 -std=c++17 make_twelve_rows.cpp -o make_twelve_rows
//   ./make_twelve_rows vector12.bin
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstring>
#include <deque>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace {
using std::uint16_t;
using std::uint32_t;
using std::uint64_t;
constexpr int width = 12;
constexpr int columns = 32;
constexpr int maxPairs = 216;
using Mask = std::array<uint16_t, columns>;

uint64_t mix(uint64_t a) {
    a = (a ^ (a >> 30)) * 0xbf58476d1ce4e5b9ULL;
    a = (a ^ (a >> 27)) * 0x94d049bb133111ebULL;
    return a ^ (a >> 31);
}

struct Hash {
    size_t operator()(const Mask &m) const {
        uint64_t hash = 0x254512ab3a8f9ULL;
        for (int i = 0; i < columns; i += 4) {
            uint64_t value;
            std::memcpy(&value, m.data() + i, sizeof(value));
            hash = mix(hash ^ value);
        }
        return hash;
    }
};

// Linear probing with full-key comparison. The fixed size is solely
// a resource limit: exhausting it fails generation, never accepts a row.
struct Seen {
    static constexpr size_t count = 1U << 24;
    std::vector<uint64_t> data = std::vector<uint64_t>(count);
    size_t used = 0;
    bool add(uint64_t key) {
        auto i = mix(key) & (count - 1);
        while (data[i]) {
            if (data[i] == key + 1) return false;
            i = (i + 1) & (count - 1);
        }
        if (++used > 3 * count / 4) throw std::runtime_error("state capacity");
        data[i] = key + 1;
        return true;
    }
};

int length(const Mask &m) {
    int n = columns;
    while (n && !m[n - 1]) --n;
    return n;
}

Mask drop(const Mask &m, int k) {
    Mask result{};
    std::copy(m.begin() + k, m.end(), result.begin());
    return result;
}

// Prefer later columns, then higher levels, complementing odd levels.
bool higher(const Mask &a, const Mask &b) {
    for (int i = columns - 1; i >= 0; --i)
        if (a[i] != b[i]) return (a[i] ^ 0xaaa) > (b[i] ^ 0xaaa);
    return false;
}

bool seed(const Mask &m, int x, int h) {
    constexpr uint16_t pattern[] = {1626, 1360, 1776, 1440, 1920, 1536};
    if ((h != 2 && h != 4) || x + 6 > columns) return false;
    for (int i = x; i < columns; ++i) {
        const int want = i < x + 6 ? pattern[i - x] : 0;
        if (((m[i] >> (h - 2)) & 2047) != want) return false;
    }
    return true;
}

// Enumerate the ten-cell triangle independently of the Lean witnesses.
// For j=y=1,...,4 its cells have relative height 0<=h<j.
int index(int j, int h) { return j * (j - 1) / 2 + h; }
int sign(int h) { return (h & 1) ? -1 : 1; }
int signature(int m, int e) {
    int result = 0;
    for (int j = 1; j <= 4; ++j) {
        int v = j > e ? 2 : j == e ? 1 : 0;
        for (int h = 0; h < j; ++h)
            if ((m >> index(j, h)) & 1) v -= sign(h);
        result |= ((v + 8) % 4) << (2 * (j - 1));
    }
    return result;
}

struct Gate {
    std::array<unsigned, 256> allow{};
    Gate() {
        std::bitset<1024> seen;
        std::vector<int> queue;
        auto add = [&](int m, int h) {
            if (!seen.test(m)) {
                seen.set(m);
                queue.push_back(m);
                for (int e = 6; e <= width; e += 2)
                    allow[signature(m, e)] |= 1U << e;
            }
            if (h) allow[signature(m, h)] |= 1U << h;
        };
        add(0, 0);
        for (size_t p = 0; p < queue.size(); ++p) {
            for (int a = 0; a < 4; ++a) {
                // Directions E,N,W,S are encoded as 0,1,2,3 here.
                int h = a, j = (a & 1) ? 4 : a + 1;
                int d = (a & 1) ? 3 : 2, m = queue[p];
                for (int t = 0; ; ++t) {
                    if (h < 0) break;
                    if (j == 5) { add(m, 0); break; }
                    if (h == j) {
                        if ((h & 1) || d) throw std::runtime_error("triangle exit");
                        add(m, h);
                        break;
                    }
                    if (t >= 1024) throw std::runtime_error("triangle timeout");
                    const int i = index(j, h), c = (m >> i) & 1;
                    m ^= 1 << i;
                    d = (d + 2 * c + 3) % 4;
                    h += d < 2 ? 1 : -1;
                    j += (d == 1) - (d == 3);
                }
            }
        }
        std::cout << "triangle masks=" << queue.size() << '\n';
    }
    unsigned operator()(const Mask &m) const {
        int sig = 0;
        for (int j = 1; j <= 4; ++j) {
            int v = 0;
            for (int h = j; h <= width; ++h)
                if ((m[h - j] >> h) & 1) v += sign(h);
            sig |= ((v + 16) % 4) << (2 * (j - 1));
        }
        return allow[sig];
    }
};

// Paired horizontal steps use d=+1 for east and -1 for west.
bool pair(uint16_t &a, int &h, int &d) {
    const int v = d * (2 * ((a >> h) & 1) - 1);
    a ^= 1U << h;
    h += v;
    if (h < 0 || h > width) return false;
    d = v * (1 - 2 * ((a >> h) & 1));
    a ^= 1U << h;
    h += d;
    return 0 <= h && h <= width;
}

enum Kind : uint32_t { unused, excluded, wall, seedLow, seedHigh, direct, project };
struct Edge {
    uint32_t target = 0;
    Kind kind = unused;
    uint32_t arg = 0;  // west height for direct; extra dropped columns for project
};

struct Row {
    Mask z{};
    std::array<std::vector<uint16_t>, 7> lanes;
    std::array<Edge, 6> edges{};
    int low = -1;
};

struct Search {
    Gate gate;
    Seen seen;
    std::unordered_map<Mask, uint32_t, Hash> ids;
    std::deque<Row> rows; // stable references on push_back
    std::deque<uint64_t> todo;
    std::array<size_t, 7> edgeCounts{};
    size_t west = 0, away = 0, pairs = 0;
    int maxLength = 0, maxX = 0, maxTime = 0;

    uint32_t intern(const Mask &z) {
        auto result = ids.emplace(z, static_cast<uint32_t>(ids.size()));
        if (result.second) {
            if (length(z) > 10) throw std::runtime_error("tail exceeds rank length");
            rows.emplace_back();
            rows.back().z = z;
            maxLength = std::max(maxLength, length(z));
        }
        return result.first->second;
    }

    void add(uint32_t id, int h, uint16_t a) {
        if (h < 0 || h > width || (h & 1) || a >= 8192)
            throw std::runtime_error("bad lane");
        const uint64_t key = (uint64_t(id) << 16) | (uint64_t(h / 2) << 13) | a;
        if (!seen.add(key)) return;
        auto &r = rows[id];
        if (r.low < 0) r.low = a & 1;
        if (r.low != (a & 1) || std::bitset<13>(a).count() % 2 != 0)
            throw std::runtime_error("lane not compactable");
        r.lanes[h / 2].push_back(a);
        todo.push_back(key);
        if (h) ++away; else ++west;
    }

    void transfer(uint32_t id, int h, uint16_t a, int d) {
        if (!pair(a, h, d)) return;
        if (d > 0 && h == 0) throw std::runtime_error("bad east height");
        add(id, d < 0 ? 0 : h, a);
    }

    Edge right(const Mask &old, int h) {
        if (!(gate(old) >> h & 1)) return {0, excluded, 0};
        Mask z = old;
        int x = 0, d = 1, t = 0;
        for (;;) {
            if (x < 0) break;
            if (x >= columns) throw std::runtime_error("column capacity");
            maxX = std::max(maxX, x);
            if (d == 1 && seed(z, x, h)) return {0, h == 2 ? seedLow : seedHigh, 0};
            if (++t > maxPairs) throw std::runtime_error("replay timeout");
            maxTime = std::max(maxTime, t);
            ++pairs;
            if (!pair(z[x], h, d)) return {0, wall, 0};
            x += d;
        }
        if (!higher(z, old)) throw std::runtime_error("nonincreasing tail");
        // Retain the shortest strictly higher suffix.  If none exists,
        // process the leading column without projecting it away.
        for (int k = length(z) - 1; k >= 0; --k) {
            auto tail = drop(z, k + 1);
            if (higher(tail, old)) {
                if (k >= 14) throw std::runtime_error("projection tag overflow");
                auto id = intern(tail);
                add(id, 0, z[k]);
                return {id, project, uint32_t(k)};
            }
        }
        return {intern(z), direct, uint32_t(h)};
    }

    void explore() {
        ids.reserve(200000);
        add(intern({}), 0, 0);
        while (!todo.empty()) {
            auto key = todo.front();
            todo.pop_front();
            const uint32_t id = key >> 16;
            const int lane = (key >> 13) & 7;
            const uint16_t a = key & 8191;
            auto &r = rows[id];
            if (!lane) {
                Mask m{};
                std::copy(r.z.begin(), r.z.end() - 1, m.begin() + 1);
                m[0] = a;
                const auto g = gate(m);
                for (int e = 2; e <= width; e += 2)
                    if ((g >> e) & 1) transfer(id, e, a, 1);
            } else {
                auto &edge = r.edges[lane - 1];
                if (edge.kind == unused) {
                    edge = right(r.z, 2 * lane);
                    ++edgeCounts[edge.kind];
                }
                if (edge.kind == direct) transfer(edge.target, int(edge.arg), a, -1);
            }
        }
        size_t waiting = 0;
        for (const auto &r : rows) waiting += !r.lanes[0].empty();
        std::cout << "rows=" << rows.size() << " waiting rows=" << waiting
                  << " west masks=" << west << " right activations=" << away
                  << "\nexclusions=" << edgeCounts[excluded] << " wall=" << edgeCounts[wall]
                  << " seed0=" << edgeCounts[seedLow] << " seed2=" << edgeCounts[seedHigh]
                  << " direct=" << edgeCounts[direct] << " projected=" << edgeCounts[project]
                  << "\nmax tail length=" << maxLength << " max x=" << maxX
                  << " max pairs=" << maxTime << " pairs=" << pairs << '\n';
    }

    void write(const char *path) const {
        if (std::ifstream(path).good()) throw std::runtime_error("output already exists");
        std::ofstream out(path, std::ios::binary);
        out.exceptions(std::ios::badbit | std::ios::failbit);
        auto put = [&](uint32_t x, int bytes) {
            for (int i = 0; i < bytes; ++i) out.put(char((x >> (8 * i)) & 255));
        };
        for (const auto &r : rows) {
            for (auto a : r.z) put(a, 2);
            for (const auto &e : r.edges) {
                put(e.target, 4);
                put(e.kind, 4);
                put(e.arg, 4);
            }
            for (const auto &l : r.lanes) {
                put(uint32_t(l.size()), 2);
                for (auto a : l) put(a, 2);
            }
        }
        out.close();
    }
};
} // namespace

int main(int argc, char **argv) try {
    if (argc != 2) throw std::runtime_error("usage: make_twelve_rows OUTPUT.bin");
    Search s;
    s.explore();
    s.write(argv[1]);
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}

