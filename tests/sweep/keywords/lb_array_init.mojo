def main():
    var ys = Array[Int, 3](fill=7)
    var zs = Array[Int, 3](copy=ys)
    print(ys, zs, ys.__contains__(value=7))
