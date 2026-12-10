def f(var x: Int) -> Int:
    return 1

def f(var x: Array[Int, 1]) -> Int:
    return 2

def main():
    print(f([3]))
