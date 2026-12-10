def f(var x: Int) -> Int:
    return 1

def f(var x: List[Int]) -> Int:
    return 2

def main():
    print(f([3]))
