def bump(mut v: List[List[Int]]) -> List[Int]:
    v[0][0] = 9
    return [2]

def take(var b: List[Int]) -> List[Int]:
    return [0]

def main():
    var v: List[List[Int]] = [[1]]
    var w: List[List[Int]] = [[v[0][0]], bump(v)]
    print(w)
    var b: List[Int] = [3]
    var z: List[List[Int]] = [[b[0]], take(b^)]
    print(z)
