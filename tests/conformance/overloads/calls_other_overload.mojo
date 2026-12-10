def f(x: Int) -> Int:
    return x + 1
def f(x: Int, y: Int) -> Int:
    return f(x) + y
def main():
    print(f(1, 2))
