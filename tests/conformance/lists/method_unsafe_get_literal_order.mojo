def k(n: Int) -> Int:
    print("k", n)
    return n

def main():
    var xs: List[Int] = [10, 20, 30]
    print(xs.unsafe_get([k(1)]))
    print(xs.unsafe_get(k(2)))
