def subtotal(readings: List[Int]) -> Int:
    var total = 0
    for i in range(len(readings)):
        if readings[i] < 0:
            continue
        if readings[i] == 0:
            break
        total += readings[i]
    return total


def main():
    var readings: List[Int] = [3, -1, 8, 0, 99]
    print(subtotal(readings))
