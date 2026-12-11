def never_taken() -> Bool:
    return False


def f(k: Int) -> Int:
    print("f", k)
    return k


def g(b: Bool) -> Bool:
    print("g", b)
    return b


def main():
    var x = 3
    if x:
        print("x")
    var z = 0
    while z:
        if never_taken(): continue
        print("never")
    if x and z:
        print("a")
    else:
        print("b")
    while x:
        x -= 1
        print(x)
    var y = 0
    while not y:
        y += 1
    print(y)
    var c = True
    if c and 1:
        print("t")
    if 0 or c:
        print("u")
    print(f(1) and f(0))
    print(f(0) and f(2))
    print(f(0) or f(3))
    print(f(4) or f(5))
    print(f(1) and g(True))
    print(g(False) or f(0))
    print(not f(7))
    if f(0) or f(6):
        print("in")
