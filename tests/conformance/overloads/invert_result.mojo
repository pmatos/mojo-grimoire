def f(x: Int) -> Int:
    return 7

def f(x: Bool) -> Int:
    return 8

def main():
    print(f(~1), f(~True))
