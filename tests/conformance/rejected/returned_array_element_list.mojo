def f(ref a: Array[List[Int], 1]) -> ref [a] List[Int]:
    return a[0]

def main():
    var v: Array[List[Int], 1] = [[1]]
    ref r = f(v)[0]
    v = [[5]]
    print(r)
