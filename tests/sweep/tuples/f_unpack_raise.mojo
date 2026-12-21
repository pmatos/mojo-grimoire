def fail(n: Int) raises -> Int:
    print("fail", n)
    raise Error("no")


def main():
    var a = 1
    var b = 2
    try:
        a, b = (7, fail(3))
    except e:
        print("caught", e)
    print(a, b)
