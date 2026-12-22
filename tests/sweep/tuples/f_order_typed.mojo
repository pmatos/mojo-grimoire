def num(n: Int) -> Int:
    print("num", n)
    return n


def main():
    var t: Tuple[Int, Int] = (num(1), num(2))
    print(t)
