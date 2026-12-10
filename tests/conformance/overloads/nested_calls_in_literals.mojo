def f(x: Int) -> Int:
    return x

def f(x: Bool) -> Int:
    return 0

def k(l: List[Int]) -> Int:
    return len(l)

def k(x: Bool) -> Int:
    return 0

def main():
    print(f(k([f(k([f(k([f(k([f(k([f(k([f(k([f(k([f(k([f(k([f(k([f(k([f(k([f(k([f(k([f(k([f(k([f(k([f(k([f(k([f(k([f(k([f(k([f(k([1]))]))]))]))]))]))]))]))]))]))]))]))]))]))]))]))]))]))]))]))]))]))]))])))
