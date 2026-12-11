def mul(mut a: Int, var c: List[Int]):
    a += 1

def g(b: Bool, l: List[Int]):
    mul(b, l)

def main():
    g(True, [1])
