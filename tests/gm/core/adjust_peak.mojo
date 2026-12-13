def trim(mut readings: List[Int]):
    var best = 0
    var i = 1
    while i < len(readings):
        if readings[i] > readings[best]:
            best = i
        i += 1
    ref highest = readings[best]
    highest -= 1


def main():
    var readings: List[Int] = [4, 8, 3, 8]
    trim(readings)
    print(readings)
