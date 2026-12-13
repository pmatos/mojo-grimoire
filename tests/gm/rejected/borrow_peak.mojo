def peak(mut readings: List[Int]) -> ref [readings] Int:
    var best = 0
    var i = 1
    while i < len(readings):
        if readings[i] > readings[best]:
            best = i
        i += 1
    return readings[best]


def main():
    var readings: List[Int] = [4, 8, 3, 8]
    ref highest = peak(readings)
    highest -= 1
    print(readings)
