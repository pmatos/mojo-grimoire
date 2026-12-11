def never_taken() -> Bool:
    return False


def f():
    var a: Array[Int, 2] = [1, 2]
    print(a[3])


def g():
    var a: Array[Int, 2] = [1, 2]
    print(a[4])


def main():
    var n = 1
    while n > 0:
        if never_taken(): continue
        f()
        n -= 1
    g()
