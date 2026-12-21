def dbl(n: Int) -> Int:
    return n * 2


def main():
    var o: Optional[Int] = 3
    print(o.map(dbl))
