def mu(mut a: List[Int]):
    a.append(1)

def main():
    var b: List[Bool] = [True]
    mu(b)
    print(len(b))
