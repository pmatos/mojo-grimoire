def f(x: Int) -> Bool:
    return True


def f(var x: Int) -> Bool:
    return False


def main():
    var a = 1
    ref r = g(1, 2) and f(a + 1)


def g(a: Int, a: Int) -> Bool:
    return True
