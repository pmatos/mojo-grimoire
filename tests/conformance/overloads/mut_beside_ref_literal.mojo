def f(mut x: Int) -> Int:
    return 1
def f(ref x: Int) -> Int:
    return 2
def main():
    print(f(3))
