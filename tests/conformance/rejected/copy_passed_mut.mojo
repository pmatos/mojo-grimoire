def bump(mut ys: List[Int]):
    ys.append(1)

def main():
    var xs = List[Int]()
    bump(xs.copy())
