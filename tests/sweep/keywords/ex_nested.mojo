def f(a: Int, b: Int = 5) -> Int:
    print(a, b)
    return a + b


def main():
    print(f(b=f(a=1), a=f(b=2, a=3)))
