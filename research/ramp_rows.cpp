// Untrusted closure search. RampCheck.lean rechecks the actual output,
// including all targets, mask inclusions, wall indices and timeout cases.
#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>

namespace {
constexpr unsigned columns = 32;
using Tape = std::array<uint16_t, columns>;
using Set = std::array<uint64_t, 32>;

struct Hash {
    size_t operator()(const Tape& b) const {
        uint64_t h = 1469598103934665603ull;
        for (unsigned i = 1; i < columns; ++i) h = (h ^ b[i]) * 1099511628211ull;
        return h;
    }
};

struct Edge {
    int height = 0;  // zero: not computed, negative: wall or seed
    uint32_t target = 0;
};

struct Row {
    Tape tape;
    std::array<Set, 6> lanes{};
    std::array<Edge, 6> edge{};
};

template <class T>
void write_hex(std::ostream& out, const T& fields, unsigned width, unsigned start = 0) {
    static constexpr char digits[] = "0123456789abcdef";
    std::string s;
    unsigned nibble = 0, used = 0;
    for (unsigned i = start; i < fields.size(); ++i) {
        for (unsigned j = 0; j < width; ++j) {
            nibble |= ((fields[i] >> j) & 1u) << used;
            if (++used == 4) {
                s.push_back(digits[nibble]);
                used = nibble = 0;
            }
        }
    }
    if (used) s.push_back(digits[nibble]);
    while (s.size() > 1 && s.back() == '0') s.pop_back();
    std::reverse(s.begin(), s.end());
    out << s;
}

class Search {
    const int dark, lip, reach;
    const size_t limit;
    std::unordered_map<Tape, uint32_t, Hash> index;
    std::deque<Row> rows;
    std::deque<uint64_t> jobs;
    std::map<std::pair<int,int>, size_t> walls;
    size_t states = 0, active = 0, returns = 0, seeds = 0, pairs = 0;
    int longest = 0, furthest = 0;

    uint32_t intern(const Tape& b) {
        auto [it, fresh] = index.emplace(b, index.size());
        if (fresh) {
            if (rows.size() >= limit) throw std::runtime_error("row limit exceeded");
            rows.push_back(Row{b});
        }
        return it->second;
    }

    void add(uint32_t row, int lane, int mask) {
        uint64_t& word = rows[row].lanes.at(lane).at(mask >> 6);
        const uint64_t bit = uint64_t(1) << (mask & 63);
        if (!(word & bit)) {
            word |= bit;
            jobs.push_back((uint64_t(row) << 14) | (lane << 11) | mask);
            ++states;
        }
    }

    // The cut column uses actual colours, including in the reflected view.
    void transfer(uint32_t row, int a, int h, int dir) {
        const int up = dir * (2 * ((a >> (h - 1)) & 1) - 1);
        a ^= 1 << (h - 1);
        h += up;
        if (h < 1 || h > 11) return;
        dir = up * (1 - 2 * ((a >> (h - 1)) & 1));
        a ^= 1 << (h - 1);
        h += dir;
        if (h < 1 || h > 11) return;
        int port = (h + dark - 1) / 2;
        if (dir > 0 && (port == 0 || 2 * port + 1 - dark != h))
            throw std::runtime_error("unexpected launch lane");
        add(row, dir > 0 ? port : 0, a);
    }

    static bool suffix(const Tape& b, int x, std::initializer_list<int> values) {
        for (int v : values) if (x >= int(columns) || b[x++] != v) return false;
        return std::all_of(b.begin() + x, b.end(), [](uint16_t v) { return v == 0; });
    }

    bool seed(const Tape& b, int x, int h) const {
        if (dark) {
            if (h == 10) return suffix(b, x, {6780,5688,7968,6528});
            return h == 8 && (suffix(b, x, {1695,1422,1992,1632}) ||
                              suffix(b, x, {7839,1422,1992,1632}));
        }
        return h == 3 && (suffix(b, x, {1626,1360,1776,1440,1920,1536}) ||
                          suffix(b, x, {7770,1360,1776,1440,1920,1536}));
    }

    bool wall(int x, int h) {
        const int top = x < lip ? 11 : x == lip ? 12 : 13;
        if (1 <= h && h <= top) return false;
        if (x > reach) throw std::runtime_error("wall beyond certified window");
        ++walls[{x,h}];
        return true;
    }

    Edge solve(Tape b, int lane) {
        ++active;
        int x = 1, h = 2 * lane + 1 - dark, dir = 1;
        for (int k = 0; k <= 200; ++k) {
            longest = std::max(longest, k);
            furthest = std::max(furthest, x);
            if (x < 0 || x >= int(columns)) throw std::runtime_error("tape overflow");
            if (wall(x, h)) return {-1, 0};
            if (!x) {
                ++returns;
                return {h, intern(b)};
            }
            if (dir > 0 && seed(b, x, h)) {
                ++seeds;
                return {-2, 0};
            }
            const int up = dir * (2 * (((b[x] >> (h - 1)) & 1) ^ dark) - 1);
            b[x] ^= 1 << (h - 1);
            h += up;
            ++pairs;
            if (wall(x, h)) return {-1, 0};
            dir = up * (1 - 2 * (((b[x] >> (h - 1)) & 1) ^ dark));
            b[x] ^= 1 << (h - 1);
            h += dir;
            x += dir;
        }
        throw std::runtime_error("pair budget exceeded");
    }

public:
    Search(int o, int p, int r, size_t n) : dark(o), lip(p), reach(r), limit(n) {
        if ((dark != 0 && dark != 1) || lip < 2 || reach < lip || reach >= int(columns))
            throw std::invalid_argument("invalid window");
    }

    void run() {
        add(intern(Tape{}), 0, dark ? 2047 : 0);
        while (!jobs.empty()) {
            const auto job = jobs.front();
            jobs.pop_front();
            const uint32_t row = job >> 14;
            const int lane = (job >> 11) & 7, mask = job & 2047;
            if (!lane) {
                for (int n = 1; n <= 5; ++n) transfer(row, mask, 2 * n + 1 - dark, 1);
            } else {
                auto& e = rows[row].edge[lane];
                if (!e.height) e = solve(rows[row].tape, lane);
                if (e.height > 0) transfer(e.target, mask, e.height, -1);
            }
        }
        std::cerr << "dark=" << dark << " lip=" << lip << " reach=" << reach
                  << " rows=" << rows.size() << " active=" << active << " states=" << states
                  << " pairs=" << pairs << " longest=" << longest << " furthest=" << furthest
                  << " returns=" << returns << " seeds=" << seeds << '\n';
        for (auto [p,n] : walls) std::cerr << p.first << '/' << p.second << ':' << n << ' ';
        std::cerr << '\n';
    }

    void write(const std::string& path) const {
        if (std::ifstream(path).good()) throw std::runtime_error("output already exists");
        std::ofstream out(path);
        out.exceptions(std::ios::badbit | std::ios::failbit);
        out << std::hex;
        for (const Row& row : rows) {
            write_hex(out, row.tape, 13, 1);
            for (const Set& lane : row.lanes) {
                out << '\t';
                write_hex(out, lane, 64);
            }
            for (int i = 1; i <= 5; ++i) out << '\t' << row.edge[i].target;
            out << '\n';
        }
        out.close();
    }
};
} // namespace

int main(int argc, char** argv) {
    try {
        if (argc != 6) throw std::invalid_argument("usage: ramp_rows dark lip reach row_limit out.tsv");
        Search search(std::stoi(argv[1]), std::stoi(argv[2]), std::stoi(argv[3]), std::stoul(argv[4]));
        search.run();
        search.write(argv[5]);
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
