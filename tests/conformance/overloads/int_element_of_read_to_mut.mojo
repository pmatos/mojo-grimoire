def f(mut x: Int) -> Int:
    return 1
def f(var x: Int) -> Int:
    return 2
def h(a: Int) -> Int:
    return f(a[0])
def main():
    print(h(5))
