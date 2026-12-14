// Optional witness search. The ordinary replay uses only the compressed
// proposals, Python and Lean. Build: g++ -O3 -std=c++17 discover.cpp -o find10
//
// Cell y in a column is bit y of a 10-bit number. Horizontal visits come
// in pairs: first turn, toggle, move vertically; then turn, toggle and
// move horizontally. The color of an untouched column is 0.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <unordered_map>
#include <vector>

using namespace std;
using Word = uint64_t;

struct Step { int col, y, east; };
Step lut[1024][10][2];

void prepare() {
    for (int c = 0; c < 1024; ++c)
        for (int y = 0; y < 10; ++y)
            for (int d : {0, 1}) {
                int up = ((c >> y) & 1) == d;
                int m = y + (up ? 1 : -1);
                if (m < 0 || m >= 10)
                    lut[c][y][d] = {0, -1, 0};
                else
                    lut[c][y][d] = {c ^ (1 << y) ^ (1 << m), m, ((c >> m) & 1) != up};
            }
}

Word mix(Word z) {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

// Search queue with insertion-order iteration and open-addressed lookup.
// Note that the high bit of a stored entry is always zero.
struct Queue {
    vector<Word> slots, items;
    unsigned mask;
    explicit Queue(unsigned n) : slots(1u << n, 0), mask((1u << n) - 1) {}
    void push(Word b) {
        unsigned i = mix(b) & mask;
        while (slots[i] && slots[i] != b + 1) i = (i + 1) & mask;
        if (slots[i]) return;
        assert(items.size() < mask);
        slots[i] = b + 1;
        items.push_back(b);
    }
    void clear() {
        fill(slots.begin(), slots.end(), 0);
        items.clear();
    }
};

// A bit here denotes a *whole* column. All 1024 colors fit in 16 words.
struct Bits {
    array<Word, 16> a{};
    void set(int c) { a[c >> 6] |= Word(1) << (c & 63); }
    bool get(int c) const { return (a[c >> 6] >> (c & 63)) & 1; }
    bool empty() const {
        for (auto z : a) if (z) return false;
        return true;
    }
    bool merge(const Bits& b) {
        bool changed = false;
        for (int i = 0; i < 16; ++i) {
            Word v = a[i] | b.a[i];
            changed |= v != a[i];
            a[i] = v;
        }
        return changed;
    }
    bool operator==(const Bits& b) const { return a == b.a; }
};

struct Hash {
    size_t operator()(const Bits& b) const {
        Word h = 0;
        for (auto z : b.a) h = h * 0x9e3779b97f4a7c15ULL + z;
        return mix(h);
    }
};

struct Branch {
    int target; // -1 = transverse exit, -2 = unknown/bad
    int fuel;
    int kind;   // 0 = west waiting, 1..5 = from east in the indicated port
    int color;  // -1 = unchanged seam (symbolic color)
};

struct Row {
    int seam;
    Word right;
    array<Bits, 6> safe;
    array<Branch, 5> out{};
    Row(int l, Word b) : seam(l), right(b) {}
};

constexpr int width = 20;
vector<Row> rows;
unordered_map<Word, int> ids;
vector<int> layer[width];

void add(int L, Word b) {
    auto ins = ids.emplace((b << 6) | L, int(rows.size()));
    if (!ins.second) return;
    layer[L].push_back(int(rows.size()));
    rows.emplace_back(L, b);
}

// First build an overlong list of suffix *candidates*. Record r is
// the newest column. Before each eastward record, slide the seam so
// that only the most recent len(r) columns need be retained. At its
// west side restart in all five parity-compatible rows.
void candidates() {
    const string schedule = "44445555556565656565";
    auto len = [&](int r) {
        return min(r + 1, schedule[min(r, width - 1)] - '0');
    };
    Queue west(22), next(20);
    vector<Word> cur{0, 2, 4, 6, 8};
    for (int r = 0; r < width; ++r) {
        int n = len(r);
        int L = r + 1 - n, shift = n + 1 - len(r + 1);
        west.clear();
        next.clear();
        auto walk = [&](Word b, int x, int y) {
            int d = 1;
            for (int f = 0; f < 4000; ++f) {
                if (x < 0) {
                    west.push(b);
                    add(L, b >> 10);
                    return;
                }
                if (x >= n) {
                    next.push(((b >> (10 * shift)) << 4) | y);
                    return;
                }
                if (!x) add(L, b >> 10);
                int c = (b >> (10 * x)) & 1023;
                Step z = lut[c][y][d];
                if (z.y < 0) return;
                b ^= Word(z.col ^ c) << (10 * x);
                x += z.east ? 1 : -1;
                y = z.y;
                d = z.east;
            }
            abort();
        };
        for (Word v : cur) walk(v >> 4, n - 1, v & 15);
        for (size_t i = 0; i < west.items.size(); ++i)
            for (int j = L % 2; j < 10; j += 2)
                walk(west.items[i], 0, j);
        cur = next.items;
    }
    assert(cur.empty());
}

// Add projected suffixes and their parity-preserving translations.
// Right sides longer than four columns need not be translated.
void extend() {
    int n = int(rows.size());
    for (int i = 0; i < n; ++i) {
        Word b = rows[i].right;
        for (int L = rows[i].seam + 1; L < width; ++L) {
            b >>= 10;
            add(L, b);
            if (!b) break;
        }
    }
    n = int(rows.size());
    for (int i = 0; i < n; ++i) {
        Word b = rows[i].right;
        if (b >> 40) continue;
        for (int L = rows[i].seam % 2; L < width; L += 2) {
            if (width - L - 1 < 6 && (b >> (10 * (width - L - 1)))) continue;
            add(L, b);
        }
    }
    for (int L = 0; L < width; ++L) add(L, 0);
}

// Follow an eastern emission using only the right suffix. Landing at
// a farther seam is safe whenever its already-processed layer accepts
// the corresponding concrete color. At the current seam the color
// remains symbolic and creates a dependency in the same layer.
Branch follow(const Row& row, int t) {
    int L = row.seam, y = 2 * t + 1 - (L % 2), x = L + 1, d = 1;
    array<int, width + 6> cols{};
    Word b = row.right;
    for (int i = 1; b; ++i, b >>= 10) cols[L+i] = b & 1023;
    auto lookup = [&](int l) -> int {
        for (int j = width - 1; j > l + 5; --j) if (cols[j]) return -1;
        Word key = 0;
        for (int j = l + 5; j > l; --j) key = (key << 10) | cols[j];
        auto it = ids.find((key << 6) | l);
        return it == ids.end() ? -1 : it->second;
    };
    for (int k = 0; k < 4000 && x < width; ++k) {
        for (int l = width - 1; l >= max(L + 1, x); --l) {
            int kind = l > x || d ? 0 : 1 + y / 2;
            int j = lookup(l);
            if (j >= 0 && rows[j].safe[kind].get(cols[l]))
                return {j, k, kind, cols[l]};
        }
        if (x == L) {
            int j = lookup(L);
            if (j < 0) break;
            return {j, k, 1 + y / 2, -1};
        }
        Step z = lut[cols[x]][y][d];
        if (z.y < 0) return {-1, k + 1, -1, -1};
        cols[x] = z.col;
        x += z.east ? 1 : -1;
        d = z.east;
        y = z.y;
    }
    return {-2, 0, 0, 0};
}

// With fixed incoming and outgoing headings and port pair, the two
// queried colors are fixed, so the column number changes by a constant.
struct Rule { Bits mask; int dest, delta; };
vector<Rule> rules[2][6];
Bits anyColor, none;

void makeRules() {
    // Two toggles preserve even population. This is a search heuristic;
    // the Lean interpreter never assumes it.
    for (int c = 0; c < 1024; ++c) if (!__builtin_parity(c)) anyColor.set(c);
    for (int p : {0, 1})
        for (int d : {0, 1})
            for (int y = p; y < 10; y += 2) {
                int kind = d ? 0 : 1 + y / 2;
                for (int m : {y-1, y+1}) {
                    if (m < 0 || m >= 10) continue;
                    for (int r : {0, 1}) {
                        Rule rule{};
                        rule.dest = r ? 1 + m / 2 : 0;
                        for (int c = 0; c < 1024; ++c) {
                            if (!anyColor.get(c)) continue;
                            Step z = lut[c][y][d];
                            if (z.y == m && z.east == r) {
                                rule.mask.set(c);
                                rule.delta = c - z.col;
                            }
                        }
                        rules[p][kind].push_back(rule);
                    }
                }
            }
}

// Keep colors whose image under the rule is allowed at the destination.
void intersect(Bits& src, const Bits& dst, const Rule& rule) {
    int d = rule.delta;
    int q = d >= 0 ? d / 64 : (d - 63) / 64;
    int r = d - 64*q;
    for (int i = 0; i < 16; ++i) {
        Word mask = rule.mask.a[i] & src.a[i];
        if (!mask) continue;
        int x = i - q;
        Word v = 0;
        if (x >= 0 && x < 16) v = dst.a[x] << r;
        if (r && x > 0 && x <= 16) v |= dst.a[x-1] >> (64-r);
        src.a[i] ^= mask & ~v;
    }
}

bool shrink(Row& row) {
    const Bits* allowed[6];
    allowed[0] = &row.safe[0];
    for (int i = 0; i < 5; ++i) {
        Branch z = row.out[i];
        if (z.target == -2) allowed[i+1] = &none;
        else if (z.target == -1 || z.color >= 0) allowed[i+1] = &anyColor;
        else allowed[i+1] = &rows[z.target].safe[z.kind];
    }
    bool changed = false;
    for (int k = 0; k < 6; ++k) {
        Bits b = row.safe[k];
        for (const auto& rule : rules[row.seam % 2][k])
            intersect(b, *allowed[rule.dest], rule);
        if (!(b == row.safe[k])) {
            row.safe[k] = b;
            changed = true;
        }
    }
    return changed;
}

// Descend from the east, solving same-seam dependencies by a greatest
// fixed point for the chosen suffix and projection graph.
void solve() {
    makeRules();
    vector<vector<int>> rev(rows.size());
    vector<bool> pending(rows.size());
    for (int L = width - 1; L >= 0; --L) {
        vector<int> q = layer[L];
        for (int id : q) {
            pending[id] = true;
            Row& row = rows[id];
            row.safe.fill(anyColor);
            for (int t = 0; t < 5; ++t) {
                Branch z = row.out[t] = follow(row, t);
                if (z.target >= 0 && z.color < 0) rev[z.target].push_back(id);
            }
        }
        auto push = [&](int j) {
            if (pending[j]) return;
            pending[j] = true;
            q.push_back(j);
        };
        for (size_t i = 0; i < q.size(); ++i) {
            int id = q[i];
            pending[id] = false;
            if (!shrink(rows[id])) continue;
            for (int j : rev[id]) push(j);
            push(id);
        }
    }
}

struct Visit {
    array<Bits, 6> masks{};
    int outgoing = 0, index = -1;
    bool pending = false;
};
unordered_map<int, Visit> active;
vector<int> reached;

// Forward saturation removes unused rows and unused colors. The order of
// insertion is also the serialization order in the compressed proposals.
void restrictToStart() {
    vector<int> q;
    auto push = [&](int j) {
        auto& v = active[j];
        if (v.pending) return;
        v.pending = true;
        q.push_back(j);
        if (v.index < 0) {
            v.index = int(reached.size());
            reached.push_back(j);
        }
    };
    int start = ids.at(0);
    assert(rows[start].safe[0].get(0));
    active[start].masks[0].set(0);
    push(start);
    for (size_t i = 0; i < q.size(); ++i) {
        int id = q[i];
        auto& v = active.at(id);
        auto& row = rows[id];
        v.pending = false;
        array<Bits, 5> out{};
        bool changed = false;
        for (int kind = 0; kind < 6; ++kind)
            for (int w = 0; w < 16; ++w)
                for (Word bits = v.masks[kind].a[w]; bits; bits &= bits-1) {
                    int c = w*64 + __builtin_ctzll(bits);
                    int y0 = (kind ? 2*kind-2 : 0) + row.seam % 2;
                    for (int y = y0; y < 10; y += 2) {
                        Step z = lut[c][y][kind == 0];
                        if (z.y >= 0) {
                            if (z.east) out[z.y / 2].set(z.col);
                            else if (!v.masks[0].get(z.col)) {
                                v.masks[0].set(z.col);
                                changed = true;
                            }
                        }
                        if (kind) break;
                    }
                }
        if (changed) push(id);
        for (int t = 0; t < 5; ++t) {
            if (out[t].empty()) continue;
            v.outgoing |= 1 << t;
            Branch z = row.out[t];
            assert(z.target != -2);
            if (z.target < 0) continue;
            Bits b;
            if (z.color < 0) b = out[t];
            else b.set(z.color);
            if (active[z.target].masks[z.kind].merge(b)) push(z.target);
        }
    }
}

void save() {
    unordered_map<Bits, int, Hash> dict;
    vector<Bits> masks;
    for (int i : reached)
        for (auto& b : active.at(i).masks)
            if (dict.emplace(b, int(masks.size())).second) masks.push_back(b);
    printf("%d %zu %zu\n", width, reached.size(), masks.size());
    for (auto& b : masks) {
        for (int i = 15; i >= 0; --i) printf("%016llx", (unsigned long long)b.a[i]);
        putchar('\n');
    }
    for (int i : reached) {
        auto& row = rows[i];
        auto& v = active.at(i);
        printf("%d %llx", row.seam, (unsigned long long)row.right);
        for (auto& b : v.masks) printf(" %d", dict.at(b));
        for (int t = 0; t < 5; ++t) {
            Branch z = row.out[t];
            if (!(v.outgoing >> t & 1)) z = {-1, 0, 0, 0};
            printf(" %d %d", z.target < 0 ? 0 : active.at(z.target).index, z.fuel);
        }
        putchar('\n');
    }
}

int main() {
    rows.reserve(300000);
    ids.reserve(500000);
    prepare();
    candidates();
    extend();
    solve();
    restrictToStart();
    save();
}

