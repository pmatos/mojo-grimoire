def idll(ref x: List[List[Int]]) -> ref [x] List[List[Int]]:
    return x
def idl(ref x: List[Int]) -> ref [x] List[Int]:
    return x
def pick(ref x: List[List[Int]], ref y: List[List[Int]]) -> ref [x, y] List[List[Int]]:
    return x
def build(q: List[List[Int]]) -> List[Int]:
    return [len(q)]
def mll(mut q: List[List[Int]]):
    q.append([5])
def main():
    var xs: List[List[Int]] = [[1, 2], [3]]
    var zs: List[List[Int]] = [[4]]
    ref e = idl(idll(xs^)[0])
    xs = [[9]]
    print(len(e))
