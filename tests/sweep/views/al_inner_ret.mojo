def pick(ref l: List[List[Int]]) -> ref [l] List[Int]:
    return l[0]

def main():
    var xs: List[List[Int]] = [[1, 2], [3]]
    var a = pick(xs)[0:]
    xs.append([4])
    print(a)
