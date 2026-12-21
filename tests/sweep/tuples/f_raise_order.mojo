def num(n: Int) -> Int:
    print("num", n)
    return n


def fail(n: Int) raises -> Int:
    print("fail", n)
    raise Error("no")


def main() raises:
    try:
        var t = (num(1), fail(2), num(3))
        print(t)
    except e:
        print("caught", e)
