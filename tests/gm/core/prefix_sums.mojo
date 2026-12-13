def accumulate(mut counts: List[Int]):
    var i = 1
    while i < len(counts):
        counts[i] += counts[i - 1]
        i += 1


def main():
    var bins: List[Int] = [3, 0, 7, 1, 5]
    accumulate(bins)
    print(bins)
    print("middle", bins[3] - bins[0])
