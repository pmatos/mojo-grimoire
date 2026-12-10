def f(x: Int) -> Int:
    return 1
def f(var x: Int) -> Int:
    return 2
def h() -> Int:
    return nope
def k() -> Int:
    var a = 1
    return f(a + 1)
def main():
    print(h() + k())
