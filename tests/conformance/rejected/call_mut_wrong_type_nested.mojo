def mu(mut a: Int, b: Int) -> Int:
    a += b
    return a

def main():
    var n = 1
    var zz = True
    print(mu(n, mu(zz, 1)))
