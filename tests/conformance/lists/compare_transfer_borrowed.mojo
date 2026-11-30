def main():
    var l: List[Int] = [1, 2]
    var m: List[Int] = [1, 2]
    print(l^ != [1, 2], [2] != l^, l^ != m^)
    print(not ([[1], [2]] == l^) and len(m) == 2)
    print(len(l), len(m))
