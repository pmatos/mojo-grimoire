def num(n: Int) -> Int:
    print("num", n)
    return n


def main():
    var o: Optional[Int] = 3
    print(o.or_else(num(7)))
