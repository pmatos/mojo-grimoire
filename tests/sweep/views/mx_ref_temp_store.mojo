def ml(n: Int) -> List[Int]:
    return [n, n + 1]

def main():
    ref r = ml(1)
    r[1:][0] = 8
    var a = r[0:]
    a[0] = 7
    print(r)
