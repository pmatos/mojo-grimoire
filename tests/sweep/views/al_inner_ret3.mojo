def pick(ref l: List[List[Int]]) -> ref [l[0]] List[Int]:
    return l[0]

def main():
    var xs: List[List[Int]] = [[1, 2], [3]]
    var a = pick(xs)[0:]
    xs[0].append(4)
    print(a)
