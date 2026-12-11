def f(x: Int) -> Int:
    return 1


def f(var x: Int) -> Int:
    return 2


def main():
    var a = 5
    ref r = f(a + 1)
    print(r)
