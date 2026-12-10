def g(mut x: Int) -> Int:
    return x

def k(l: List[Int]) -> Int:
    return 1

def k(x: Bool) -> Int:
    return 2

def main():
    print(k(g(3)))
