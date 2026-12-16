// Untrusted finite-state search. Only the resulting Lean row checks matter.
// The header is a pinned prefix of make_energy_rows.cpp: k=4 gates,
// 13-bit replay, first actual off-band column (not peak displacement).
#include "vent_prefix.hpp"

namespace {
constexpr int TOP = 10;
constexpr int PHASE0 = 0, PHASE1 = 1, SPENT1 = 2, SPENT2 = 3;
int remaining(int phase) { return phase == PHASE0 || phase == SPENT2 ? 2 : 1; }
int west(int h) { return 8 + min(2, h / 2); }

bool retry(const Mask& z, int h, int limit) {
    array<uint32_t, MAXCOLS + 1> b{};
    for (int i = 0; i < MAXCOLS; ++i) b[i+1] = z[i] << 4;
    int d = 0, x = 1;
    for (int t = 0; t < 1024; ++t) {
        if (h > WIDTH) return x >= limit;
        if (h < -4 || x < 0 || x > MAXCOLS || (x == 0 && h >= 0)) return false;
        int c = (b[x] >> (h+4)) & 1;
        b[x] ^= 1u << (h+4);
        d = (d + 2*c + 3) % 4;
        x += (d == 0) - (d == 2);
        h += d < 2 ? 1 : -1;
    }
    return false;
}

struct Action {
    int tag = -1, out = 0, direct = -1, projected = -1, lead = 0;
    bool tried = false, drop = false, timed = false;
};
struct Row {
    Mask z{};
    array<Action, WIDTH/2> act;
    array<unique_ptr<bitset<4096>>, 12> ok;
    int lo = -1, latch = -1, gateIndex = 0, phase = 0;
};
struct Search {
    unordered_map<Mask, int, H> ids;
    deque<Row> rows;
    unordered_set<uint64_t> fails, active;
    int allocs = 0;

    int intern(const Mask& m, int phase) {
        if (m.back()) throw runtime_error("no room for the phase tag");
        auto key = m;
        key.back() = phase;
        auto [it, added] = ids.emplace(key, int(rows.size()));
        if (added) {
            if (rows.size() > 1200000) throw runtime_error("row cap");
            rows.emplace_back();
            auto& r = rows.back();
            r.z = m;
            r.phase = phase;
            for (int j = 1; j <= K; ++j) {
                int v = 0;
                for (int h = j+1; h <= WIDTH; ++h)
                    v += ((m[h-j-1] >> h) & 1) * (1 - 2*(h&1));
                r.gateIndex |= (v & 3) << (2*(j-1));
            }
        }
        return it->second;
    }

    int sigAt(int id, int a) const {
        int s = rows[id].gateIndex;
        for (int j = 1; j <= K; ++j) if ((a >> j) & 1) {
            int k = 2*(j-1), old = (s >> k) & 3;
            s ^= (old ^ ((old + 1 - 2*(j&1)) & 3)) << k;
        }
        return s;
    }

    bool pairStep(int id, int a, int h, int d) {
        int u = d * (2*((a >> h) & 1) - 1);
        a ^= 1 << h;
        h += u;
        if (h > WIDTH) {
            auto& r = rows[id];
            if (r.phase == SPENT1) return true;
            if (r.phase != PHASE1) return solve(id, TOP, a);
            if (r.latch < 0) r.latch = intern(r.z, SPENT1);
            return solve(r.latch, TOP, a);
        }
        if (h < 0) return true;
        d = u * (1 - 2*((a >> h) & 1));
        a ^= 1 << h;
        h += d;
        if (h < 0 || h > WIDTH) return true;
        return solve(id, d > 0 ? h/2 : west(h), a);
    }

    Action& prep(int id, int e) {
        auto& r = rows[id];
        auto& p = r.act[e/2-1];
        if (p.tag != -1) return p;
        if (!((allowed(r.z) >> e) & 1)) {
            p.tag = 5;
            return p;
        }
        auto b = r.z;
        auto [tag, t, x, h] = replay(b, e);
        bool lob = r.phase == PHASE0 && tag == 1 && x == 0 && h > WIDTH;
        if (lob) {
            if (t != 1 || e != WIDTH) throw runtime_error("unexpected lob");
            tag = 0;
            h = WIDTH;
        }
        if (tag == 4) throw runtime_error("oversize replay");
        p.tag = tag;
        p.timed = tag == 1 && h < 0 && x+2 > remaining(r.phase);
        if (tag) return p;
        p.out = h;
        p.direct = intern(b, lob ? SPENT2 : r.phase);
        if (remaining(r.phase) == 2) {
            p.projected = intern(drop(b, 1), lob || r.phase == SPENT2 ? SPENT1 : PHASE1);
            p.lead = b[0];
        }
        return p;
    }

    bool branch(int id, int lane, int a) {
        auto& r = rows[id];
        if (lane >= 8) {
            int g = western[lane-8][sigAt(id, a)];
            // A high loop can give a new top episode with no net flip.
            if (r.phase == PHASE0 && (a & 4096) && ((g >> 12) & 1) &&
                    lane != TOP && !solve(id, TOP, a)) return false;
            for (int e = 2; e <= WIDTH; e += 2)
                if (((g >> e) & 1) && !pairStep(id, a, e, 1)) return false;
            return true;
        }
        auto& p = prep(id, lane*2);
        if (p.timed) return retry(r.z, lane*2, r.phase == PHASE0 ? 2 : 1);
        if (p.tag) return true;
        if (p.projected >= 0 && !p.tried) {
            p.tried = true;
            p.drop = solve(p.projected, west(p.out), p.lead);
        }
        return p.drop || pairStep(p.direct, a, p.out, -1);
    }

    bool solve(int id, int lane, int a) {
        auto& r = rows[id];
        auto& v = r.ok[lane];
        if (!v) {
            v = make_unique<bitset<4096>>();
            if (++allocs > 2750000) throw runtime_error("lane cap");
        }
        if (r.lo < 0) r.lo = a & 1;
        if ((a & 1) != r.lo) throw runtime_error("inconsistent bottom bit");
        if (v->test(a >> 1)) return true;
        uint64_t key = (uint64_t(id) << 20) | (lane << 15) | a;
        if (fails.count(key)) return false;
        if (!active.insert(key).second || active.size() > 20000)
            throw runtime_error("cycle or depth cap");
        bool ok = branch(id, lane, a);
        active.erase(key);
        if (ok) v->set(a >> 1);
        else fails.insert(key);
        return ok;
    }

    // Keep only rows reached from the white cut under the chosen hints.
    // The ok bits double as the queue's unvisited set.
    struct Node {
        int id = 0, latch = 0;
        array<vector<uint16_t>, 12> lanes;
        array<int, 7> next{0}, tag{0};
    };
    void extract(ostream& out) {
        vector<int> nr(rows.size(), -1);
        deque<Node> data;
        deque<uint64_t> todo;
        long long visits = 0;
        int phases[4] = {}, latches = 0, projections = 0, retries = 0, lobs = 0;
        auto row = [&](int id) {
            if (nr.at(id) < 0) {
                nr[id] = int(data.size());
                data.emplace_back();
                data.back().id = id;
                ++phases[rows[id].phase];
            }
            return nr[id];
        };
        auto add = [&](int x, int l, int a) {
            auto& w = data[x];
            auto& r = rows[w.id];
            auto& lane = r.ok[l];
            if (!lane || (a&1) != r.lo) throw runtime_error("invalid lane");
            if (!lane->test(a >> 1)) {
                if (fails.count((uint64_t(w.id) << 20) | (l << 15) | a))
                    throw runtime_error("negative target");
                return;
            }
            lane->reset(a >> 1);
            w.lanes[l].push_back(a);
            todo.push_back((uint64_t(x) << 20) | (l << 15) | a);
            ++visits;
        };
        auto step = [&](int x, int a, int h, int d) {
            auto& v = data[x];
            auto& r = rows[v.id];
            int u = d * (2*((a >> h) & 1) - 1);
            a ^= 1 << h;
            h += u;
            if (h > WIDTH) {
                if (r.phase == PHASE1) {
                    if (r.latch < 0) throw runtime_error("missing latch");
                    if (!v.latch) {
                        v.latch = row(r.latch);
                        ++latches;
                    }
                    add(v.latch, TOP, a);
                } else if (r.phase != SPENT1) add(x, TOP, a);
                return;
            }
            if (h < 0) return;
            d = u * (1 - 2*((a >> h) & 1));
            a ^= 1 << h;
            h += d;
            if (h < 0 || h > WIDTH) return;
            add(x, d > 0 ? h/2 : west(h), a);
        };
        add(row(0), TOP, 0);
        while (!todo.empty()) {
            auto key = todo.front();
            todo.pop_front();
            int x = key >> 20, l = (key >> 15) & 31, a = key & 32767;
            auto& v = data[x];
            auto& r = rows[v.id];
            if (l >= 8) {
                int g = western[l-8][sigAt(v.id, a)];
                if (r.phase == PHASE0 && (a & 4096) && ((g >> 12) & 1)) add(x, TOP, a);
                for (int e = 2; e <= WIDTH; e += 2)
                    if ((g >> e) & 1) step(x, a, e, 1);
            } else {
                auto& p = r.act[l-1];
                auto& code = v.tag[l];
                auto& dest = v.next[l];
                if (!code) {
                    if (p.tag < 0) throw runtime_error("missing action");
                    if (p.tag) {
                        code = p.tag == 5 ? 98 : 99;
                        if (p.timed) ++retries;
                        continue;
                    }
                    if (r.phase == PHASE0 && rows[p.direct].phase == SPENT2) ++lobs;
                    if (p.drop) {
                        code = 1;
                        dest = row(p.projected);
                        add(dest, west(p.out), p.lead);
                        ++projections;
                    } else {
                        code = -1;
                        dest = row(p.direct);
                    }
                }
                if (code == -1) step(dest, a, p.out, -1);
            }
        }
        auto put16 = [&](unsigned v) {
            if (v > 65535) throw runtime_error("word overflow");
            out.put(char(v & 255));
            out.put(char(v >> 8));
        };
        auto put32 = [&](unsigned v) { put16(v & 65535); put16(v >> 16); };
        for (auto& v : data) {
            auto& r = rows[v.id];
            for (auto c : r.z) put16(c);
            put32(4*v.latch + r.phase);
            for (int i = 1; i <= 6; ++i) {
                int tag = v.tag[i], d = tag == 98 ? 15 : tag == 1 ? 1 : 0;
                put32(v.next[i]*16u + d);
            }
            for (int i : {8,9,10,11,1,2,3,4,5,6}) {
                auto& a = v.lanes[i];
                sort(a.begin(), a.end());
                put16(a.size());
                for (auto x : a) put16(x);
            }
        }
        cout << "rows=" << data.size() << " phases=";
        for (int cnt : phases) cout << cnt << ",";
        cout << " latch=" << latches << " states=" << visits << " proj=" << projections
             << " retries=" << retries << " lob=" << lobs << endl;
    }
};
}

int main(int argc, char** argv) {
    if (argc != 2 || ifstream(argv[1]).good()) return 1;
    tri(4);
    Search search;
    if (!search.solve(search.intern({}, PHASE0), TOP, 0)) return 2;
    ofstream out(argv[1], ios::binary);
    search.extract(out);
    out.close();
    return out ? 0 : 3;
}
