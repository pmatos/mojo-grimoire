def main() raises:
    var us: List[Float64] = [0.185974116080308, 0.8176269699118912, 0.30871582396511754]
    for u in us:
        print(Float64(Float16(u)))
