def g(x: Int) -> Int:
    return x
def f(x: Int) -> Int:
    return 1
def f(var x: Int) -> Int:
    return 2
def main():
    var a = 1
    print(g(f(a + 1), 2))
