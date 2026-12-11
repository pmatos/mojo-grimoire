def mk(var a: Array[Int, 2]) -> Array[Int, 3]:
    return a^.concat([9])
def main():
    var c = mk([1, 2])
    print(c[2])
