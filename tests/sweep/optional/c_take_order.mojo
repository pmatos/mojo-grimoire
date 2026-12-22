def num(n: Int) -> Int:
    print("num", n)
    return n


def main():
    var o: Optional[Int] = 3
    var t = (o.take(), num(1), Bool(o))
    print(t)
