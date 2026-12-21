def num(n: Int) -> Int:
    print("num", n)
    return n


def main():
    var o: Optional[Int] = None
    print(num(1), o.value(), num(2))
