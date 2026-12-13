def main():
    var a = 1
    print(f(a + 1))

def f(i: Int) -> Int:
    return i

def f(var j: Int) -> Int:
    return 0

def f(xs: List[X]) -> Int:
    return 0

struct X:
    var a: Nope
