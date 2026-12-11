def f(x: Int) -> Bool:
    return True


def f(var x: Int) -> Bool:
    return False


def main():
    var a = 1
    ref r = f(a + 1) and True
