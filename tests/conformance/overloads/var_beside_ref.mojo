def f(var x: Int) -> Int:
    return 1
def f(ref x: Int) -> Int:
    return 2
def main():
    var a = 5
    print(f(3), f(a))
