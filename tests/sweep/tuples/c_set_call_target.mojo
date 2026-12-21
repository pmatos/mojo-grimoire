def num(n: Int) -> Int:
    print("num", n)
    return n


def main():
    var a = 0
    a, num(3) = (4, 5)
    print(a)
