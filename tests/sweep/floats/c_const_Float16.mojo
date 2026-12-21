def main():
    print(Float16(1.5) + Float16(2.25), Float16(1.0) / Float16(4.0), Float16(7.5) // Float16(2.0), Float16(-7.5) % Float16(2.0))
    print(Float16(1.0) < Float16(2.0), -Float16(0.0), Float16(2.0) ** 3)
