// Cyclic word metric for the actual smooth shifts. Finite data only.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Word = std::uint64_t;

void run(int k) {
    const unsigned n = 1u << k, blocks = n/64, mask = blocks-1;
    std::vector<unsigned> steps;
    for (unsigned a = 1; a < n; a *= 2)
        for (unsigned h = a; h < n; h *= 3) steps.push_back(h);
    std::vector<Word> ball(blocks), next(blocks);
    ball[0] = 1;
    unsigned reached = 1, peak = 1;
    double mean = 0, moment = 0;
    std::cout << "layers " << k << " 1";
    for (unsigned d = 1; reached < n; ++d) {
        if (d > static_cast<unsigned>(k)) throw std::logic_error("diameter");
        next = ball;
        for (auto s : steps) {
            unsigned shift = s/64, low = s%64;
            for (unsigned j = 0; j < blocks; ++j) {
                unsigned idx = (j-shift)&mask;
                Word v = ball[idx] << low;
                if (low) v |= ball[(idx-1)&mask] >> (64-low);
                next[j] |= v;
            }
        }
        unsigned total = 0;
        for (Word word : next) total += std::popcount(word);
        unsigned layer = total-reached;
        if (layer == 0 || (d == 1 && layer != steps.size()))
            throw std::logic_error("invalid layer");
        std::cout << ' ' << layer;
        mean += double(layer)*d/n;
        moment += double(layer)*d*d/n;
        peak = std::max(peak,layer);
        ball.swap(next);
        reached = total;
    }
    std::cout << "\nk=" << k << " mean=" << mean << " variance=" << moment-mean*mean
              << " peak fraction=" << double(peak)/n << std::endl;
}

int main(int argc, char **argv) {
    int end = argc > 1 ? std::stoi(argv[1]) : 22;
    if (end < 6 || end > 26) return 1;
    for (int k = 6; k <= end; ++k) run(k);
}
