def f(ref x: Int) -> Int:
    return 1
def f(x: Bool) -> Int:
    return 2
def main():
    var a = 1
    print(f(a), f(5))
