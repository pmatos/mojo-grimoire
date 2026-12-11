def f(x: Int) -> Int:
    return 1
def f(var x: Int) -> Int:
    return 2
def f(x: Bool) -> Int:
    return 3
def main():
    var a = 1
    print(f(a + 1))
